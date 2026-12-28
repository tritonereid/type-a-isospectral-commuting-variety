import Proof.V23GeometricDual
import Proof.V23GeometricOrdered
import Proof.V19DepthSmoothLocal

/-!
# Coherent sheaves on the Hilbert scheme

Quasi-coherence and finite generation on every nonempty chart give
the local module condition. Pullback to the ordered correspondence
preserves this condition through scalar extension on the same atlas.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules IsoComm.V19.Hilb.Affine Glued Smooth External Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 90000

def coherent (n m : ℕ) : ObjectProperty (Glued.base n m).Modules :=
  fun M => M.IsQuasicoherent ∧ ∀ (S : Finset (Fin (count n m))) (hS : S.Nonempty),
    Module.Finite (A S) (Sec (baseMap S hS) M)

theorem dual_coherent (n m : ℕ) : coherent n m (dualBundle n m) := by
  refine ⟨inferInstance,?_⟩
  intro S hS
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact Module.Finite.equiv (dualChart hS).symm

theorem coherent_pull_finite {n m : ℕ} {M : (Glued.base n m).Modules}
    (hM : coherent n m M) (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Module.Finite (U S) (Sec (orderedMap S hS) (P (pr₁ n m) M)) := by
  have := hM.1
  have := hM.2 S hS
  exact Module.Finite.equiv (pullEquiv (orderedMap_pr₁ S hS) M)

end IsoComm.V19.Hilb.Geometric
