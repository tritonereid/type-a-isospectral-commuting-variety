import Proof.V24TestPushJoint
import Proof.V24TestPushStalk

/-!
# Proposition 5.1, the finite tests after taking supported cohomology

For every short exact sequence of module sheaves whose quotient is
the pulled-back product with a finite locally free factor, the first
map is monic on the degree-rank supported direct image. Projecting out
of the middle term now gives a jointly monic family. This holds both
in the module-sheaf category of Definition 4.4 and on its stalks.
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

variable (S : ShortComplex (Glued.ordered n m).Modules)
    (hS : S.ShortExact) (M : (Glued.base n m).Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (e : S.X₃ ≅ Bundles.orderedTensor M Finset.univ)
    {ι : Type} [Fintype ι] {B : (Glued.ordered n m).Modules}
    (p : ι → (S.X₂ ⟶ B)) (j : ι → (B ⟶ S.X₂)) (hid : ∑ i, p i ≫ j i = 𝟙 S.X₂)

include hid

theorem decompose :
    ∑ i, (F s).map (S.f ≫ p i) ≫ (F s).map (j i) = (F s).map S.f :=
  sum_tests (F s) S.f (T:=fun _ => B) p j hid

include hS e

theorem joint {W : Ringed.Modules (Parts.inclusion s)} (u v : W ⟶ (F s).obj S.X₁)
    (he : ∀ i, u ≫ (F s).map (S.f ≫ p i) = v ≫ (F s).map (S.f ≫ p i)) : u = v :=
  joint_cancel (F s) S.f (T:=fun _ => B) p j hid (mono s S hS M e) u v he

theorem detect {W : Ringed.Modules (Parts.inclusion s)} (u : W ⟶ (F s).obj S.X₁)
    (he : ∀ i, u ≫ (F s).map (S.f ≫ p i) = 0) : u = 0 :=
  joint_zero (F s) S.f (T:=fun _ => B) p j hid (mono s S hS M e) u he

variable (z : (Parts.openPart s).toScheme)

theorem joint_stalk (x y : (atStalk s z).obj S.X₁)
    (he : ∀ i, (atStalk s z).map (S.f ≫ p i) x = (atStalk s z).map (S.f ≫ p i) y) :
    x = y :=
  elements S.f (T:=fun _ => B) p j hid (atStalk s z) (mono_stalk s z S hS M e) x y he

theorem detect_stalk (x : (atStalk s z).obj S.X₁)
    (he : ∀ i, (atStalk s z).map (S.f ≫ p i) x = 0) : x = 0 :=
  joint_stalk s S hS M e p j hid z x 0 (fun i => by rw [he,map_zero])

end IsoComm.V23.TestPush
