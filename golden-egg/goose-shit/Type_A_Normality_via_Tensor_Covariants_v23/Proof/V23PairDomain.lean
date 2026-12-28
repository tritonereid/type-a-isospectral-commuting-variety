import Proof.V19DepthDimAffine
import Mathlib.RingTheory.Localization.BaseChange

/-! # Tensoring with subalgebras of a purely transcendental extension -/
noncomputable section
namespace IsoComm.V23.Pair
open scoped Classical nonZeroDivisors TensorProduct
open Algebra
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 650000
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

lemma tensor_rat (σ : Type) (K : Type) [Field K] [Algebra k K]
    [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] [IsDomain A]
    (e : B →ₐ[k] K) (he : Function.Injective e) : IsDomain (A ⊗[k] B) := by
  let R := MvPolynomial σ k
  let E := MvPolynomial.algebraTensorAlgEquiv (σ := σ) k A
  have : IsDomain (A ⊗[k] R) := Function.Injective.isDomain E E.injective
  let j := Algebra.TensorProduct.includeRight (R := k) (A := A) (B := R)
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective
  let φ : (A ⊗[k] R) →ₐ[A] (A ⊗[k] K) :=
    Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom k R K)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] R) (A ⊗[k] K) :=
    .of_algebraMap_eq fun x => (φ.commutes x).symm
  have : IsLocalization (R⁰.map j) (A ⊗[k] K) :=
    IsLocalization.tensorProduct_tensorProduct_right k A R⁰ K (by
      apply RingHom.ext
      intro x
      change φ (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] (algebraMap R K x)
      rw [show φ = Algebra.TensorProduct.map (AlgHom.id A A)
        (IsScalarTower.toAlgHom k R K) from rfl, Algebra.TensorProduct.map_tmul]
      rfl)
  have : IsDomain (A ⊗[k] K) := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := R⁰.map j)
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hx))
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id k A) e)
    (TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := A)) e.toLinearMap
      Function.injective_id he)

end IsoComm.V23.Pair
