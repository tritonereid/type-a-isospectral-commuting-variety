import Proof.V24DepthPushCompose
import Proof.V24DepthPushKernel

/-!
# Support commutes with direct image in the bounded-below derived category

No properness or flatness is required. The natural isomorphism is
induced by the canonical kernel morphism on actual sheaves, and works
with arbitrary module sheaves on Noetherian schemes.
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

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)

theorem push_after_support [NoetherianSpace X] (W : X.Opens) :
    derives (supported W) (pushforward f) :=
  viaClass _ _ (push_resolutions f)
    (fun I _ => support_flasque W (injective_flasque I))

theorem support_after_push [NoetherianSpace Y] :
    derives (pushforward f) (supported V) :=
  viaClass _ _ (flasque_resolutions V)
    (fun I _ => push_flasque f (injective_flasque I))

def supportedPush [NoetherianSpace X] [NoetherianSpace Y] :
    (supported (f ⁻¹ᵁ V)).rightDerivedFunctorPlus ⋙ (pushforward f).rightDerivedFunctorPlus ≅
      (pushforward f).rightDerivedFunctorPlus ⋙ (supported V).rightDerivedFunctorPlus :=
  deriveSquare (pushSupport f V) (push_after_support f _) (support_after_push f V)

end IsoComm.V23.DepthPush
