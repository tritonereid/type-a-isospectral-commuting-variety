import Proof.V19CxBockCech

/-!
# Product and submodule descriptions of reduction
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

variable {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

lemma red_pi (L : List R) (x : ∀ i, N i) :
    x ∈ red L (∀ i, N i) ↔ ∀ i, x i ∈ red L (N i) := by
  unfold red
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

lemma reg_pi {L : List R} (h : ∀ i, IsWeaklyRegular (N i) L) :
    IsWeaklyRegular (∀ i, N i) L := by
  constructor
  intro k hk
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro x hx
  refine (red_pi _ _).mpr fun i => ?_
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
    ((h i).regular_mod_prev k hk) _ ((red_pi _ _).mp hx i)

variable {M : Type} [AddCommGroup M] [Module R M]

lemma red_sub (L : List R) {A : Submodule R M} (x : A) :
    x ∈ red L A ↔ x.val ∈ Ideal.ofList L • A := by
  have h : (red L A).map A.subtype = Ideal.ofList L • A := by
    rw [red,Submodule.map_smul'',Submodule.map_top,Submodule.range_subtype]
  rw [← h]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,he⟩
    rwa [← (show y = x from Subtype.ext he)]

lemma map_reduction {N : Type} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) {A : Submodule R M} {B : Submodule R N}
    (hf : ∀ x ∈ A, f x ∈ B) {L : List R} {x : M}
    (hx : x ∈ Ideal.ofList L • A) : f x ∈ Ideal.ofList L • B := by
  have h : A.map f ≤ B := Submodule.map_le_iff_le_comap.mpr (fun _ hu => hf _ hu)
  have ht : f x ∈ (Ideal.ofList L • A).map f := ⟨x,hx,rfl⟩
  rw [Submodule.map_smul''] at ht
  exact smul_mono_right _ h ht

open Cx Cech Compress
variable {t : ℕ} (X : Cover R M t) (L : List R)

lemma red_term {a : ℕ} (ha : 0 < a) (x : X.cube.Term a) :
    x ∈ red L (X.cube.Term a) ↔
      ∀ S : Finset (Fin t), S.card = a → row X x S ∈ Ideal.ofList L • X.sec S := by
  erw [red_pi (N:=fun E : Cell t a => ↥(X.part E.val))]
  constructor
  · intro hx S hS
    rw [row_apply X x hS,← X.part_eq (Finset.card_pos.mp (hS.symm ▸ ha))]
    exact (red_sub L _).mp (hx ⟨S,hS⟩)
  · intro hx E
    apply (red_sub L _).mpr
    have h := hx E.val E.property
    rwa [row_apply X x E.property,← X.part_eq (Finset.card_pos.mp (E.property.symm ▸ ha))] at h

lemma reg_term (h : ∀ S : Finset (Fin t), S.Nonempty → IsWeaklyRegular (X.sec S) L)
    (a : ℕ) : IsWeaklyRegular (X.cube.Term (a+1)) L := by
  apply reg_pi (N:=fun E : Cell t (a+1) => ↥(X.part E.val))
  intro E
  have hs : E.val.Nonempty := Finset.card_pos.mp (by rw [E.property]; omega)
  exact (congrArg (fun A : Submodule R M => IsWeaklyRegular A L) (X.part_eq hs)).mpr (h _ hs)

end IsoComm.V19.Bock

