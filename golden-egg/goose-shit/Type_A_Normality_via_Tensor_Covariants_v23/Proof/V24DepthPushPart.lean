import Proof.V24DepthPushOpen
import Proof.V24DepthPushClosed
import Proof.V24RingedLower

/-!
# Direct images and a locally closed stratum

Pulling back a locally closed stratum first pulls back its ambient
open subscheme, then its closed immersion. Combining the open and
closed natural isomorphisms gives base change for local cohomology,
expressed after direct image into the ambient open.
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

variable {X Y T : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (i : T ⟶ U.toScheme)
    [IsClosedImmersion i]

abbrev pulled := pullback (projection f U) i
abbrev into : pulled f U i ⟶ (lifted f U).toScheme := pullback.fst (projection f U) i

lemma complement :
    Ringed.complement (into f U i) = projection f U ⁻¹ᵁ Ringed.complement i := by
  apply TopologicalSpace.Opens.ext
  change (Set.range (pullback.fst (projection f U) i))ᶜ = _
  rw [Scheme.Pullback.range_fst]
  rfl

lemma noetherian_open [NoetherianSpace Y] : NoetherianSpace U.toScheme :=
  NoetherianSpace.set (U : Set Y)

variable [NoetherianSpace X] [NoetherianSpace Y]

def partSquare :
    (restrictFunctor (lifted f U).ι).rightDerivedFunctorPlus ⋙
      Ringed.derived (into f U i) ⋙ Closed.directD (into f U i) ⋙
        (pushforward (projection f U)).rightDerivedFunctorPlus ≅
    (pushforward f).rightDerivedFunctorPlus ⋙ (restrictFunctor U.ι).rightDerivedFunctorPlus ⋙
      Ringed.derived i ⋙ Closed.directD i := by
  have := noetherian_open U
  have := noetherian_open (lifted f U)
  exact Functor.isoWhiskerLeft _ (closedSquare (projection f U) (into f U i) i
      (complement f U i)) ≪≫
    Functor.isoWhiskerRight (restrictPushDerived f U).symm (Ringed.derived i ⋙ Closed.directD i)

theorem layer_lower (L : DerivedCategory.Plus X.Modules) (r : ℤ)
    (h : LowerSupport (into f U i)
      ((restrictFunctor (lifted f U).ι).rightDerivedFunctorPlus.obj L) r) :
    LowerSupport i ((restrictFunctor U.ι).rightDerivedFunctorPlus.obj
      ((pushforward f).rightDerivedFunctorPlus.obj L)) r := by
  have := noetherian_open U
  have := noetherian_open (lifted f U)
  have hs := push_lower (projection f U) _ _ (complement f U i) _ r h
  exact Lower.of_iso hs ((Ringed.derived i).mapIso ((restrictPushDerived f U).app L))

theorem part_lower (L : DerivedCategory.Plus X.Modules) (r : ℤ)
    (h : ∀ a : ℤ, a < r → IsZero
      ((Ringed.onPart (lifted f U).ι (into f U i) a).obj L)) :
    ∀ a : ℤ, a < r → IsZero ((Ringed.onPart U.ι i a).obj
      ((pushforward f).rightDerivedFunctorPlus.obj L)) :=
  layer_lower f U i L r h

end IsoComm.V23.DepthPush
