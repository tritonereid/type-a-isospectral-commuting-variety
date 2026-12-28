import Proof.V24DepthInputEstimate
import Proof.V24DepthInputOpen

/-!
# Stalk projective dimension and local cohomology of the ordered tensor

These are estimates for the sheaf on the ordered scheme, pulled back
from a product of universal factors and a finite locally free sheaf.
The local support is the pullback of the closed diagonal defining the
closure of the stratum. At a point of the stratum its localization cuts
out precisely the stratum.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules Glued V19.Hilb.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 125000

variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (Q : Ideal (U S)) [Q.IsPrime] (hq : underPoint Q ∈ s.locus)
  (hS : S.Nonempty) (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
  (J : Finset (Fin n))

abbrev onChart := (Bundles.orderedTensor M J).restrict (orderedMap S hS)
abbrev asPoint (Q : Ideal (U S)) [Q.IsPrime] : PrimeSpectrum (U S) := ⟨Q,inferInstance⟩
abbrev chartStalk (Q : Ideal (U S)) [Q.IsPrime] :=
  Support.point (R:=CommRingCat.of (U S)) (asPoint Q)

include hq

theorem stalk_estimate :
    HasProjectiveDimensionLE ((Support.linearStalk (orderedMap S hS (asPoint Q))).obj
      (Bundles.orderedTensor M J)) (cost s J) := by
  rw [← projectiveDimension_le_iff, affine_dimension (orderedMap S hS) (asPoint Q),
    projectiveDimension_le_iff]
  exact stalk_bound (A:=CommRingCat.of (U S)) (asPoint Q)
    (onChart hS M J) (sections_bound J s Q hq M hS)

theorem stalk_grade :
    (s.rank : ℕ∞) ≤ (supportIdeal s Q).depth ((chartStalk Q).obj (onChart hS M J)) := by
  exact le_trans (sections_depth s Q hq hS M J)
    (stalk_depth (A:=CommRingCat.of (U S)) (asPoint Q) (onChart hS M J) (pullDiagonal s S)).ge

theorem vanish (a : ℕ) (ha : a < s.rank) :
    IsZero ((chartStalk Q).obj
      (((Support.supported (Support.apart (R:=CommRingCat.of (U S))
        (pullDiagonal s S))).rightDerived a).obj (onChart hS M J))) := by
  have := noetherian_ordered S
  have := sections_finite J M hS
  exact local_support (A:=CommRingCat.of (U S)) (asPoint Q) (onChart hS M J)
    (pullDiagonal s S) (pull_le s Q hq) s.rank (sections_depth s Q hq hS M J) a ha


end IsoComm.V23.DepthInput
