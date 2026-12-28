import Proof.V24IntegralDerived
import Proof.V24IntegralLocus

/-!
# Realizing an exact functor on the ordinary derived category

After forgetting the bounded-below presentation, the right derived functor
of an exact functor is canonically its termwise realization.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def exactBefore :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory ≅
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι := by
  have := exact_unit_iso F
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ F.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapCochainComplexPlusCompι.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.Plus.QCompιIso D).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso F.rightDerivedFunctorPlusUnit) _ ≪≫
    Functor.associator _ _ _

def exactIso :
    DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory ≅
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι :=
  Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    _ _ _ _ (exactBefore F)

lemma exactIso_app (K : CochainComplex.Plus C) :
    (exactIso F).hom.app (DerivedCategory.Plus.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K.obj ≫
        DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnit.app K) := by
  simp [exactIso,exactBefore]
  erw [CategoryTheory.Functor.map_id,Category.id_comp]

end IsoComm.V23.Integral

