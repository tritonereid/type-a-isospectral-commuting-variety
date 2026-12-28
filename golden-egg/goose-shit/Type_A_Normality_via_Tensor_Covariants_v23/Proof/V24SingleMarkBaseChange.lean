import Proof.V24SingleMarkStalk
import Proof.V24DepthPushOpen
import Proof.V24IntegralExact
import Proof.V19CxBalanceUnit

/-! # Local isomorphisms and derived direct image over an open -/

noncomputable section
namespace IsoComm.V23.SingleMark
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
  Scheme.Modules V19.Cech
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 87000

lemma derived_single {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {M N : C} (f : M ⟶ N) (hf : IsIso (F.map f)) :
    IsIso (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  have h := transport (F.mapDerivedCategorySingleFunctor 0).symm f
    (Functor.map_isIso (singleFunctor D 0) (F.map f))
  apply (isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι).mp
  exact transport (Integral.exactIso F) ((DerivedCategory.Plus.singleFunctor C 0).map f) h

variable {X Y : Scheme.{0}} (p : X ⟶ Y) (V : Y.Opens)

abbrev restrictDerived := (restrictFunctor V.ι).mapDerivedCategory

theorem push_local {M N : X.Modules} (f : M ⟶ N)
    (hf : IsIso ((restrictFunctor (p ⁻¹ᵁ V).ι).map f)) :
    IsIso ((restrictDerived V).map (Balance.singleMap (pushforward p) f)) := by
  let g := (DerivedCategory.Plus.singleFunctor _ 0).map f
  have h₁ := derived_single (restrictFunctor (p ⁻¹ᵁ V).ι) f hf
  have h₂ := transport (DepthPush.restrictPushDerived p V).symm g
    (Functor.map_isIso (pushforward (DepthPush.projection p V)).rightDerivedFunctorPlus
      ((restrictFunctor (p ⁻¹ᵁ V).ι).rightDerivedFunctorPlus.map g))
  exact transport (Integral.exactIso (restrictFunctor V.ι)).symm
    ((pushforward p).rightDerivedFunctorPlus.map g)
      (Functor.map_isIso DerivedCategory.Plus.ι
        (((pushforward p).rightDerivedFunctorPlus ⋙
          (restrictFunctor V.ι).rightDerivedFunctorPlus).map g))


end IsoComm.V23.SingleMark
