import Proof.V19DepthTensor
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability

/-! # Polynomial extension of a flat ideal under compatible changes of coordinates -/

noncomputable section
namespace IsoComm.V19.Depth
open MvPolynomial TensorProduct

lemma flat_congr {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] (e : R ≃+* S) (g : M ≃+ N)
    (he : ∀ r x, g (r • x) = e r • g x) [Module.Flat S N] : Module.Flat R M := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l f x h
  have h' : ∑ i, e (f i) • g (x i) = 0 := by
    simp only [← he,← map_sum,h,map_zero]
  obtain ⟨k,a,y,hy,ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h'
  refine ⟨k,fun i j => e.symm (a i j),fun j => g.symm (y j),fun i => ?_,fun j => ?_⟩
  · apply g.injective
    simp only [map_sum,he,e.apply_symm_apply,g.apply_symm_apply,hy]
  · apply e.injective
    simp only [map_sum,map_mul,e.apply_symm_apply,map_zero,ha]

section Ideal
variable {A : Type*} [CommRing A] (S : Type*) [CommRing S] [Algebra A S]
  (I : Ideal A)

def extended : (S ⊗[A] I) →ₗ[S] S :=
  (AlgebraTensorModule.rid A S S).toLinearMap.comp (I.subtype.baseChange S)

lemma extended_tmul (x : S) (a : I) :
    extended S I (x ⊗ₜ[A] a) = algebraMap A S a.val * x :=
  Algebra.smul_def _ _

lemma extended_injective [Module.Flat A S] : Function.Injective (extended S I) :=
  (AlgebraTensorModule.rid A S S).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=S) I.subtype
      (Submodule.injective_subtype I))

lemma extended_range : LinearMap.range (extended S I) = I.map (algebraMap A S) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul x a =>
      rw [extended_tmul,mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ a.property)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact ⟨1 ⊗ₜ[A] (⟨a,ha⟩ : I),by rw [extended_tmul,mul_one]⟩

def extendedEquiv [Module.Flat A S] : (S ⊗[A] I) ≃ₗ[S] ↥(I.map (algebraMap A S)) :=
  (LinearEquiv.ofInjective _ (extended_injective S I)).trans
    (LinearEquiv.ofEq _ _ (extended_range S I))

end Ideal

section Transport
variable {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    (J : Ideal S)

variable {I J} in
def idealChange (h : I.map e.toRingHom = J) : ↥I ≃+ ↥J where
  toFun x := ⟨e x.val, h ▸ Ideal.mem_map_of_mem _ x.property⟩
  invFun y := ⟨e.symm y.val, by
    have hy : y.val ∈ I.map e.toRingHom := h.ge y.property
    rw [Ideal.mem_map_iff_of_surjective _ e.surjective] at hy
    obtain ⟨x,hx,he⟩ := hy
    rwa [← show e x = _ from he,e.symm_apply_apply]⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

end Transport

theorem flat_extension {A B R T σ : Type*} [CommRing A] [CommRing B] [Algebra B A]
    [CommRing T] [CommRing R] [Algebra T R]
    (e : R ≃+* MvPolynomial σ A) (f : T ≃+* MvPolynomial σ B)
    (h : ∀ t, e (algebraMap T R t) = MvPolynomial.map (algebraMap B A) (f t))
    {I : Ideal A} {J : Ideal R} (hJ : J.map e.toRingHom = I.map (algebraMap A (MvPolynomial σ A)))
    [Module.Flat B I] : Module.Flat T J := by
  let θ : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A := AlgEquiv.refl
  let U := extend B A I σ θ
  let V := extendedEquiv (MvPolynomial σ A) I
  let W := idealChange e hJ
  let E := U.trans V.toAddEquiv
  have he (p : MvPolynomial σ B) (z : MvPolynomial σ B ⊗[B] I) :
      E (p • z) = MvPolynomial.map (algebraMap B A) p • E z := by
    change V (extend _ _ _ _ θ (p • z)) = _ • V (extend _ _ _ _ θ z)
    rw [extend_smul,map_smul]
    rfl
  refine flat_congr f (W.trans E.symm) ?_
  intro t x
  apply E.injective
  change E (E.symm (W (t • x))) = E (f t • E.symm (W x))
  rw [E.apply_symm_apply,he,E.apply_symm_apply]
  apply Subtype.ext
  change e (t • x.val) = MvPolynomial.map (algebraMap B A) (f t) * e x.val
  rw [Algebra.smul_def,map_mul,h]

end IsoComm.V19.Depth
