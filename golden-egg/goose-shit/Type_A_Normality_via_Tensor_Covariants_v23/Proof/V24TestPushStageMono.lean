import Proof.V24TestPushStage

/-!
# The family of tests on a whole layer

Apply the support bound before direct image and the base-change
comparison on the prime strata. The stalk criterion for supported
cohomology extends the estimate to their union. The quotient in the
test sequence then gives the required monomorphism via the connecting
morphism for the composite derived functor.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Stratum V19.Hilb V19.Hilb.Glued
open V19.Hilb.External V19.Hilb.Compare
open Layers Comparison
variable {n m r : ℕ}
open V19.Hilb.Geometric

abbrev stageTotal (n m r : ℕ) : DerivedCategory.Plus (Glued.ordered n m).Modules ⥤
    DerivedCategory (Ringed.Modules (inc n m r)) :=
  (pushforward (pr₂ n m)).rightDerivedFunctorPlus ⋙
    DepthPush.part (Parts.U n m r) (inc n m r) ⋙ DerivedCategory.Plus.ι

abbrev stageF (n m r : ℕ) := degree (stageTotal n m r) r

instance stage_additive (n m r : ℕ) : (stageF n m r).Additive := by
  unfold stageF degree
  infer_instance

variable (hr : 2 ≤ r) (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]

include hr

theorem stage_bound :
    Closed.Lower (inc n m r) (onStage r (Bundles.pushPlus M Finset.univ)) r :=
  assemble_lower (Bundles.pushPlus M Finset.univ) (by decide : 0 < 2) hr
    (fun p _ => DepthPush.lemma48_via_base_change (PrimeStratum p.asIdeal) M)

theorem stage_mono (n m : ℕ) :
    Mono ((stageF n m r).map (Tests.orderedRow (baseSix n m)).f) := by
  have hz := stage_bound hr (Tests.Q n m) ((r:ℤ)-1) (sub_one_lt _)
  exact mono_step (Tests.ordered_short _) (stageTotal n m r) r
    (hz.of_iso ((degree (stageTotal n m r) ((r:ℤ)-1)).mapIso (Tests.lastIso n m)))


end IsoComm.V23.TestPush
