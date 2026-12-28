import Proof.V24DepthPushCancel
import Proof.V24DepthPushClosed
import Proof.V24DepthPushRings

/-!
# Base change on the inverse-image ringed spaces

Consider a commuting square of schemes with closed vertical arrows,
where the lower preimage of the complement is the upper complement.
The supported right derived functor commutes with direct image between
the ringed subspaces. This is an isomorphism on the derived categories
of modules for the inverse image rings themselves.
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

variable {X Y Z T : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ X} {j : T ⟶ Y}
    {g : Z ⟶ T} (w : i ≫ f = g ≫ j)

instance onModules_additive : (onModules w).Additive where
  map_add := by intros; rfl

variable [IsClosedImmersion j]

def directDerivedSquare :
    Closed.directD i ⋙ (pushforward f).rightDerivedFunctorPlus ≅
      (onModules w).rightDerivedFunctorPlus ⋙ Closed.directD j :=
  deriveSquare (directSquare w) (starting_direct i _) (Integral.composite_exact _ _)

variable [IsClosedImmersion i] [NoetherianSpace X] [NoetherianSpace Y]

def onSupport (he : Ringed.complement i = f ⁻¹ᵁ Ringed.complement j) :
    Ringed.derived i ⋙ (onModules w).rightDerivedFunctorPlus ≅
      (pushforward f).rightDerivedFunctorPlus ⋙ Ringed.derived j :=
  cancelDirect j (Ringed.derived i ⋙ (onModules w).rightDerivedFunctorPlus)
    ((pushforward f).rightDerivedFunctorPlus ⋙ Ringed.derived j)
    (Functor.isoWhiskerLeft (Ringed.derived i) (directDerivedSquare w).symm ≪≫
      closedSquare f i j he)

end IsoComm.V23.DepthPush
