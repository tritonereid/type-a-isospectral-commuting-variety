import Proof.V24DepthPushDerived
import Proof.V24DepthPushLower
import Proof.V24ClosedDerived

/-!
# Pushing the support bound across a closed square

We compare the actual functor of Definition 4.4, followed by direct
image from the closed space, with its analogue on the target. Taking
the lower cohomological bound through this square needs no tor
hypotheses and no properness.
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

variable {X Y Z T : Scheme.{0}} (f : X ⟶ Y)
    (i : Z ⟶ X) (j : T ⟶ Y) [IsClosedImmersion i] [IsClosedImmersion j]

abbrev LowerSupport (i : Z ⟶ X) [IsClosedImmersion i] (L : DerivedCategory.Plus X.Modules)
    (r : ℤ) := Lower ((Ringed.derived i).obj L) r

theorem support_iff (L : DerivedCategory.Plus X.Modules) (r : ℤ) :
    LowerSupport i L r ↔
      Lower ((supported (Ringed.complement i)).rightDerivedFunctorPlus.obj L) r := by
  constructor
  · intro h
    exact (Lower.derived h (Closed.direct i)).of_iso ((Closed.returnIso i).app L)
  · intro h a ha
    exact ((Ringed.pull i).map_isZero (h a ha)).of_iso (Ringed.cohomologyIso i L a)

variable [NoetherianSpace X] [NoetherianSpace Y]
    (he : Ringed.complement i = f ⁻¹ᵁ Ringed.complement j)

def supportSquare (he : Ringed.complement i = f ⁻¹ᵁ Ringed.complement j) :
    (supported (Ringed.complement i)).rightDerivedFunctorPlus ⋙
      (pushforward f).rightDerivedFunctorPlus ≅
    (pushforward f).rightDerivedFunctorPlus ⋙
      (supported (Ringed.complement j)).rightDerivedFunctorPlus := by
  rw [he]
  exact supportedPush f _

def closedSquare (he : Ringed.complement i = f ⁻¹ᵁ Ringed.complement j) :
    Ringed.derived i ⋙ Closed.directD i ⋙ (pushforward f).rightDerivedFunctorPlus ≅
      (pushforward f).rightDerivedFunctorPlus ⋙ Ringed.derived j ⋙ Closed.directD j :=
  Functor.isoWhiskerRight (Closed.returnIso i).symm _ ≪≫
    supportSquare f i j he ≪≫
      Functor.isoWhiskerLeft _ (Closed.returnIso j)

include he in
theorem push_lower (L : DerivedCategory.Plus X.Modules) (r : ℤ) (h : LowerSupport i L r) :
    LowerSupport j ((pushforward f).rightDerivedFunctorPlus.obj L) r := by
  rw [support_iff] at h ⊢
  exact (h.derived (pushforward f)).of_iso ((supportSquare f i j he).app L).symm

end IsoComm.V23.DepthPush
