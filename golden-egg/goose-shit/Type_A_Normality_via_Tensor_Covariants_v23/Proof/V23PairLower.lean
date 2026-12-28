import Proof.V19DepthDimAffine
import Mathlib.RingTheory.FiniteStability

/-! # Lower bound on dimension by tensoring two normalizations -/
noncomputable section
namespace IsoComm.V23.Pair
open scoped Classical TensorProduct
open Algebra V19.Hilb
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 650000
variable (k A B : Type) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [IsDomain A] [IsDomain B] [FiniteType k A] [FiniteType k B]

lemma parameters (a : ℕ) (h : (a : Cardinal) ≤ trdeg k A) :
    ∃ d : ℕ, a ≤ d ∧ ∃ f : MvPolynomial (Fin d) k →ₐ[k] A, Function.Injective f := by
  obtain ⟨d,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite R A := hf
  rw [← trdeg_add_eq k R, trdeg_eq_zero_iff.mpr (Algebra.IsIntegral.isAlgebraic (R:=R) (A:=A)),
    add_zero] at h
  exact ⟨d,by simpa [R] using h,f,hi⟩

theorem lower [IsDomain (A ⊗[k] B)] (a b : ℕ) (h : (a : Cardinal) ≤ trdeg k A)
    (h' : (b : Cardinal) ≤ trdeg k B) : (↑(a+b) : WithBot ℕ∞) ≤ ringKrullDim (A ⊗[k] B) := by
  obtain ⟨d,hd,f,hf⟩ := parameters k A a h
  obtain ⟨e,he,g,hg⟩ := parameters k B b h'
  let i := (Algebra.TensorProduct.map f g).comp
    (MvPolynomial.tensorEquivSum k (Fin d) (Fin e) k).symm.toAlgHom
  have hi : Function.Injective i :=
    (TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg).comp
      (MvPolynomial.tensorEquivSum k (Fin d) (Fin e) k).symm.injective
  have : FiniteType k (A ⊗[k] B) := FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨t,ht,ht'⟩ := Dimension.affine k (A ⊗[k] B)
  have hl := trdeg_le_of_injective i hi
  rw [ht'] at hl
  have hh : d+e ≤ t := by simpa [← Nat.cast_add] using hl
  rw [ht,← WithBot.coe_natCast,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_le]
  omega

end IsoComm.V23.Pair
