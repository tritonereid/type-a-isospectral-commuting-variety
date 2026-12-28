import Proof.V24DepthPushCompose
import Proof.V23GeometricInjective

/-!
# Open base change for the direct image of modules

For any scheme morphism the restriction of a direct image to an
open subscheme can be computed over its inverse image. Deriving
the square uses exactness and preservation of injectives by open
restriction.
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
open CategoryTheory.Functor

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)

abbrev lifted := f ⁻¹ᵁ U
abbrev projection : (lifted f U).toScheme ⟶ U.toScheme := f ∣_ U

def square :
    pushforward (lifted f U).ι ⋙ pushforward f ≅ pushforward (projection f U) ⋙ pushforward U.ι :=
  pushforwardComp _ _ ≪≫ pushforwardCongr (morphismRestrict_ι f U).symm ≪≫
    (pushforwardComp _ _).symm

def restrictUnit :
    pushforward f ⋙ restrictFunctor U.ι ⟶
      (restrictFunctor (lifted f U).ι ⋙ pushforward (lifted f U).ι) ⋙
        pushforward f ⋙ restrictFunctor U.ι :=
  whiskerRight (restrictAdjunction (lifted f U).ι).unit (pushforward f ⋙ restrictFunctor U.ι)

instance unit_app (M : X.Modules) : IsIso ((restrictUnit f U).app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  have k : W ≤ (lifted f U).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    have hv : U.ι ''ᵁ V ≤ U := by
      calc
        _ ≤ U.ι ''ᵁ ⊤ := U.ι.image_mono le_top
        _ = U := by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
    exact ((Opens.map f.base).map (homOfLE hv)).le
  have e : (lifted f U).ι ''ᵁ ((lifted f U).ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,inf_eq_right.mpr k]
  exact inferInstanceAs (IsIso (M.presheaf.map (eqToHom e).op))

instance unit_iso : IsIso (restrictUnit f U) := NatIso.isIso_of_isIso_app _

def restrictPush :
    pushforward f ⋙ restrictFunctor U.ι ≅
      restrictFunctor (lifted f U).ι ⋙ pushforward (projection f U) :=
  asIso (restrictUnit f U) ≪≫
    isoWhiskerLeft (restrictFunctor (lifted f U).ι)
      (isoWhiskerRight (square f U) (restrictFunctor U.ι) ≪≫
        isoWhiskerLeft (pushforward (projection f U)) (restrictFunctorAdjCounitIso U.ι))

def restrictPushDerived :
    (pushforward f).rightDerivedFunctorPlus ⋙ (restrictFunctor U.ι).rightDerivedFunctorPlus ≅
      (restrictFunctor (lifted f U).ι).rightDerivedFunctorPlus ⋙
        (pushforward (projection f U)).rightDerivedFunctorPlus :=
  deriveSquare (restrictPush f U) (Integral.composite_exact _ _)
    (viaInjective _ _ (fun I _ => V19.Hilb.Geometric.inj_restrict _ I))

end IsoComm.V23.DepthPush
