import Proof.V23PairAction
import Proof.V23PairDimension
import Proof.V23KoszulDiagonal

/-!
# Positive exactness of the equivariant diagonal complex on each chart pair

The support condition is furnished by invariant polynomials. The length
of the complex equals the established grade bound for the common cycle.
-/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra Koszul
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {n m : ℕ} (S T : Finset (Fin (count n m)))

abbrev P := ExtAlg (Product S T) S
abbrev Q := ExtAlg (Product S T) T
abbrev X := polynomial (Product S T) S
abbrev Y := polynomial (Product S T) T
abbrev rho := extAction S (Product S T)
abbrev tau := extAction T (Product S T)
abbrev differential := equivDiff (D := Product S T) (G := Orderings m) (ι := CoordIndex n m) (k := ℂ) (P := P S T) (Q := Q S T)
  (X S T) (Y S T) (rho S T) (tau S T)
  (equivariant S (Product S T)) (equivariant T (Product S T))

variable {S T}
theorem exact_positive (hS : S.Nonempty) (hT : T.Nonempty) (q : ℕ) :
    Function.Exact (differential S T (q+1)) (differential S T q) := by
  have := finite hS hT
  have hD := FiniteType.isNoetherianRing ℂ (Product S T)
  have hp := ext_finite (Product S T) S hS
  have hq := ext_finite (Product S T) T hT
  have hp' := ext_projective (Product S T) S hS
  have hq' := ext_projective (Product S T) T hT
  let iv := cardInvertible ℂ (Product S T) (Orderings m)
  exact @invariant_exact (Product S T) (P S T) (Q S T) (Orderings m)
    _ _ _ _ _ _ ℂ (CoordIndex n m) _ _ _
    (X S T) (Y S T) (rho S T) (tau S T) labels
    (equivariant S (Product S T)) (equivariant T (Product S T))
    _ _ _ iv hD hp hp' hq hq' _ _ _ (Symmetric.B n m)
    Subtype.val (fun r => left S T (Symmetric.chow S r)) (fun r => right S T (Symmetric.chow T r))
    (invariant (Product S T) S) (invariant (Product S T) T) (cycles_grade hS hT) q

end IsoComm.V23.Pair
