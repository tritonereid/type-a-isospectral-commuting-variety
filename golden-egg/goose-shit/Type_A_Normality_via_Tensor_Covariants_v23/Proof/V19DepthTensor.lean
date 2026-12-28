import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Flat.Basic

/-!
# Regular sequences and adjoining polynomial variables

For a B-flat A-module M, the polynomial extension A[t] ⊗[A] M is flat
over B[t]. We need this after changes of the free variables over A, so the
statement below transports a regular sequence along an arbitrary A-automorphism
of A[t]. Only an additive identification respecting the selected scalars is
needed in order to transfer regularity.
-/

noncomputable section
namespace IsoComm.V19.Depth
open TensorProduct MvPolynomial RingTheory.Sequence

section Transfer
variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N]

lemma regular_transport (e : M ≃+ N) (f : R → S)
    (he : ∀ a x, e (a • x) = f a • e x)
    {L : List R} (h : IsWeaklyRegular M L) :
    IsWeaklyRegular N (L.map f) :=
  (AddEquiv.isWeaklyRegular_congr (e:=e) (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun a _ => he a))).mp h

lemma regular_equiv (e : R ≃+* S) {L : List R} (h : IsWeaklyRegular R L) :
    IsWeaklyRegular S (L.map e) :=
  regular_transport e.toAddEquiv e (fun _ _ => map_mul e _ _) h

lemma flat_transfer [Module.Flat R M] {L : List R} (h : IsWeaklyRegular R L) :
    IsWeaklyRegular M L :=
  ((TensorProduct.lid R M).isWeaklyRegular_congr _).mp h.isWeaklyRegular_rTensor

lemma regular_pi_mem (L : List R) {ι : Type*} (x : ι → M) :
    x ∈ (Ideal.ofList L • ⊤ : Submodule R (ι → M)) ↔
      ∀ i, x i ∈ (Ideal.ofList L • ⊤ : Submodule R M) := by
  induction L generalizing x with
  | nil => simp [funext_iff]
  | cons a L ih =>
    simp only [Ideal.ofList_cons_smul,Submodule.mem_sup,
      Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
    constructor
    · rintro ⟨_,⟨u,rfl⟩,y,hy,rfl⟩ i
      exact ⟨_,⟨u i,rfl⟩,_,(ih y).mp hy i,rfl⟩
    intro h
    choose v hv y hy he using h
    choose u hu using hv
    exact ⟨v,⟨u,funext hu⟩,y,(ih y).mpr hy,funext he⟩

lemma regular_pi (ι : Type*) {L : List R} (h : IsWeaklyRegular M L) :
    IsWeaklyRegular (ι → M) L := by
  constructor
  intro k hk
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro x hx
  rw [regular_pi_mem] at hx ⊢
  intro i
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (h.regular_mod_prev k hk) _ (hx i)

end Transfer

section Extend
variable (B A M σ : Type*) [CommRing B] [CommRing A] [Algebra B A] [AddCommGroup M]
  [Module B M] [Module A M] [IsScalarTower B A M]

def extend (e : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A) :
    (MvPolynomial σ B ⊗[B] M) ≃+ (MvPolynomial σ A ⊗[A] M) :=
  (TensorProduct.comm B _ _).toAddEquiv.trans <|
    ((AlgebraTensorModule.cancelBaseChange B A A M (MvPolynomial σ B)).symm.toAddEquiv).trans <|
      ((LinearEquiv.lTensor M ((algebraTensorAlgEquiv B A).trans e).toLinearEquiv).toAddEquiv).trans
        (TensorProduct.comm A _ _).toAddEquiv

variable {B A M σ}

lemma extend_tmul (e : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A)
    (p : MvPolynomial σ B) (x : M) :
    extend B A M σ e (p ⊗ₜ[B] x) = e (MvPolynomial.map (algebraMap B A) p) ⊗ₜ[A] x := by
  simp [extend]

lemma extend_smul (e : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A)
    (p : MvPolynomial σ B) (x : MvPolynomial σ B ⊗[B] M) :
    extend B A M σ e (p • x) = e (MvPolynomial.map (algebraMap B A) p) • extend B A M σ e x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul q x =>
    rw [smul_tmul',smul_eq_mul,extend_tmul,extend_tmul,smul_tmul',smul_eq_mul,map_mul,map_mul]

theorem regular_extension (M : Type*) [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower B A M] [Module.Flat B M] (e : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A)
    {L : List (MvPolynomial σ B)} (h : IsWeaklyRegular (MvPolynomial σ B) L) :
    IsWeaklyRegular (MvPolynomial σ A ⊗[A] M)
      (L.map (fun p => e (MvPolynomial.map (algebraMap B A) p))) :=
  regular_transport (extend B A M σ e) _ (extend_smul e) (flat_transfer h)

end Extend
end IsoComm.V19.Depth
