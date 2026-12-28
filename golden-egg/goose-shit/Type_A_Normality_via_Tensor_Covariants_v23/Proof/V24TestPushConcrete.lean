import Proof.V24TestPushMain
import Proof.V24TestsEvaluation

/-!
# Joint monicity of the actual geometric tests

The middle term projects onto copies of the sheaf in (6). The tests
on (5) are polynomial multiplication followed by evaluation at one.
We obtain joint cancellation in the module category of Definition 4.4
and on elements at every stratum point.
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
open V19 V19.Hilb V19.Hilb.Glued V19.Cx
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
open V19.Hilb.Geometric V19.Hilb.Smooth V19.Hilb.Procesi

theorem geometric_mono :
    Mono ((F s).map (Tests.orderedRow (baseSix n m)).f) :=
  mono s (Tests.orderedRow (baseSix n m)) (Tests.ordered_short _)
    (Tests.Q n m) (Tests.lastIso n m)

theorem geometric_stalk (z : (Parts.openPart s).toScheme) :
    Function.Injective ((atStalk s z).map (Tests.orderedRow (baseSix n m)).f) :=
  injective_stalk s z (Tests.orderedRow (baseSix n m)) (Tests.ordered_short _)
    (Tests.Q n m) (Tests.lastIso n m)

variable {W : Ringed.Modules (Parts.inclusion s)}

theorem evaluations_cancel (u v : W ⟶ (F s).obj (Geometric.five n m))
    (he : ∀ t : Gen n m, u ≫ (F s).map (Tests.ev (generator n m t)) =
      v ≫ (F s).map (Tests.ev (generator n m t))) : u = v := by
  refine joint s (Tests.orderedRow (baseSix n m)) (Tests.ordered_short _)
    (Tests.Q n m) (Tests.lastIso n m) (Tests.out _) (Tests.back _) (Tests.ordered_total _)
      u v ?_
  intro t
  rw [Tests.eval_formula]
  exact he t

theorem evaluations_zero (u : W ⟶ (F s).obj (Geometric.five n m))
    (he : ∀ t : Gen n m, u ≫ (F s).map (Tests.ev (generator n m t)) = 0) : u = 0 :=
  evaluations_cancel s u 0 (fun t => by rw [he,zero_comp])

theorem polynomial_tests (u : W ⟶ (F s).obj (Geometric.five n m))
    (he : ∀ r : R n m, u ≫ (F s).map (Geometric.poly r) ≫
      (F s).map (Tests.evOne n m) = 0) : u = 0 :=
  evaluations_zero s u (fun t => by rw [Tests.ev, Functor.map_comp]; exact he _)

variable (z : (Parts.openPart s).toScheme)

theorem evaluations_injective (x y : (atStalk s z).obj (Geometric.five n m))
    (he : ∀ t : Gen n m,
      (atStalk s z).map (Tests.ev (generator n m t)) x =
      (atStalk s z).map (Tests.ev (generator n m t)) y) : x = y := by
  refine joint_stalk s (Tests.orderedRow (baseSix n m)) (Tests.ordered_short _)
    (Tests.Q n m) (Tests.lastIso n m) (Tests.out _) (Tests.back _) (Tests.ordered_total _)
      z x y ?_
  intro t
  rw [Tests.eval_formula]
  exact he t

theorem evaluations_detect (x : (atStalk s z).obj (Geometric.five n m))
    (he : ∀ t : Gen n m, (atStalk s z).map (Tests.ev (generator n m t)) x = 0) : x = 0 :=
  evaluations_injective s z x 0 (fun t => by rw [he,map_zero])

end IsoComm.V23.TestPush
