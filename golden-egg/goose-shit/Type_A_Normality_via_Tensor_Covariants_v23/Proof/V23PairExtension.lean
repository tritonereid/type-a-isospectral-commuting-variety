import Proof.V23PairOrbit
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-! # The Procesi algebra on an arbitrary base change of a chart -/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ} (D : Type) [CommRing D] (S : Finset (Fin (count n m)))
  [Algebra (A S) D]

abbrev ExtAlg := D ⊗[A S] U S

theorem ext_finite (hS : S.Nonempty) : Module.Finite D (ExtAlg D S) := by
  have := Procesi.finite hS
  exact Module.Finite.base_change (A S) D (U S)

theorem ext_projective (hS : S.Nonempty) : Module.Projective D (ExtAlg D S) := by
  have := Procesi.projective hS
  infer_instance

def inclusion : U S →ₐ[A S] ExtAlg D S := Algebra.TensorProduct.includeRight

theorem inclusion_base (x : A S) :
    inclusion D S (includeBase S x) =
      algebraMap D (ExtAlg D S) (algebraMap (A S) D x) := by
  rw [← IsScalarTower.algebraMap_apply (A S) D (ExtAlg D S)]
  exact (inclusion D S).commutes x

theorem inclusion_apply (x : U S) : inclusion D S x = (1:D) ⊗ₜ[A S] x := rfl

variable [Algebra ℂ D] [IsScalarTower ℂ (A S) D]

def polynomial : R n m →ₐ[ℂ] ExtAlg D S :=
  ((inclusion D S).restrictScalars ℂ).comp (coords S)

theorem invariant (r : Symmetric.B n m) :
    polynomial D S r.val =
      algebraMap D (ExtAlg D S) (algebraMap (A S) D (Symmetric.chow S r)) :=
  inclusion_base D S (Symmetric.chow S r)

theorem polynomial_span (hS : S.Nonempty) :
    Submodule.span D (Set.range (polynomial D S)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul d u =>
    have he : d ⊗ₜ[A S] u = d • inclusion D S u := by
      rw [inclusion_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he]
    apply Submodule.smul_mem
    rw [← Procesi.expand hS u,map_sum]
    apply Submodule.sum_mem
    intro t _
    rw [map_smul,← IsScalarTower.algebraMap_smul D]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Procesi.generator n m t,rfl⟩)

end IsoComm.V23.Pair
