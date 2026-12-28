import Proof.V24DepthPushPart
import Proof.V24DepthInputMain
import Proof.V19DepthOpenRees

/-!
# The proper projection and the depth bound in Lemma 4.8

The derived support calculation takes place on the actual preimage
stratum of the ordered scheme. Open base change and the derived support
square carry the estimate to the geometric direct image. This argument
uses the source estimate from the finite free resolutions.
-/

noncomputable section
namespace IsoComm.V23.DepthPush
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry Scheme.Modules TopologicalSpace
open V19.Cech.Direct Support
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Cx V19.Hilb V19.Hilb.Glued

variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
    (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (J : Finset (Fin n))

theorem ordered_noetherian (n m : ℕ) : AlgebraicGeometry.IsNoetherian (Glued.ordered n m) := by
  have := Glued.proper n m
  have := QuasiCompact.compactSpace_of_compactSpace (pr₂ n m)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (pr₂ n m) }

theorem source_bound :
    ∀ a : ℤ, a < s.rank → IsZero
      ((Ringed.onPart (lifted (pr₂ n m) (Parts.U n m s.rank)).ι
        (into (pr₂ n m) (Parts.U n m s.rank) (Parts.inclusion s)) a).obj
          (DepthInput.degreeZero (Bundles.orderedTensor M J))) :=
  DepthInput.lower s M J

theorem target_bound (a : ℤ) (ha : a < s.rank) :
    IsZero (Ringed.localSheaf s (Bundles.pushPlus M J) a) := by
  have := ordered_noetherian n m
  exact part_lower (pr₂ n m) (Parts.U n m s.rank) (Parts.inclusion s)
    (DepthInput.degreeZero (Bundles.orderedTensor M J)) s.rank
      (source_bound s M J) a ha

theorem lemma48 (a : ℤ) (ha : a < s.rank) :
    IsZero (Ringed.localSheaf s (Bundles.pushPlus M Finset.univ) a) :=
  target_bound s M Finset.univ a ha

end IsoComm.V23.DepthPush
