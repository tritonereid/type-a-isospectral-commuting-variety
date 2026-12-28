import Proof.V24DepthPushOrdered
import Proof.V24DepthPushStratum

/-!
# Derived base change and Lemma 4.8

The functor on the inverse-image stratum takes modules over the
inverse image of the source structure sheaf to modules over the inverse
image of the target structure sheaf. Its right derived functor commutes
with local cohomology. We use this comparison and the depth calculation
on the ordered scheme to recover the lower bound after direct image.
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

abbrev supportImage : Ringed.Modules (DepthInput.inside s) ⥤ Ringed.Modules (Parts.inclusion s) :=
  between (pr₂ n m) (Parts.U n m s.rank) (Parts.inclusion s)

abbrev source := part (DepthInput.layer s) (DepthInput.inside s)
abbrev target := part (Parts.U n m s.rank) (Parts.inclusion s)

def comparison :
    source s ⋙ (supportImage s).rightDerivedFunctorPlus ≅
      (pushforward (pr₂ n m)).rightDerivedFunctorPlus ⋙ target s := by
  have := ordered_noetherian n m
  exact changePart (pr₂ n m) (Parts.U n m s.rank) (Parts.inclusion s)

variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (J : Finset (Fin n))

def product_comparison :
    (supportImage s).rightDerivedFunctorPlus.obj
      ((source s).obj (DepthInput.degreeZero (Bundles.orderedTensor M J))) ≅
      (target s).obj (Bundles.pushPlus M J) :=
  (comparison s).app _

theorem lower_after_push :
    Lower ((target s).obj (Bundles.pushPlus M J)) s.rank := by
  have h : Lower ((source s).obj (DepthInput.degreeZero (Bundles.orderedTensor M J))) s.rank :=
    DepthInput.lower s M J
  exact (h.derived (supportImage s)).of_iso (product_comparison s M J).symm

theorem lemma48_via_base_change (a : ℤ) (ha : a < s.rank) :
    IsZero (Ringed.localSheaf s (Bundles.pushPlus M Finset.univ) a) :=
  lower_after_push s M Finset.univ a ha

end IsoComm.V23.DepthPush
