import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The comparison for a composite of two right derived functors

We use the canonical units on bounded-below cochain complexes. The
comparison is an isomorphism if the second functor is exact.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000

variable {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
    [Abelian C] [Abelian D] [Abelian B] [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ B) [F.Additive] [G.Additive]

omit [EnoughInjectives D] in
lemma exact_unit_iso [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsIso F.rightDerivedFunctorPlusUnit := by
  refine Functor.isIso_of_isRightDerivedFunctor_of_inverts
    (W:=CochainComplex.Plus.quasiIso C) _ _ ?_
  intro X Y f hf
  have : QuasiIso f.hom := hf
  apply Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
  rw [CochainComplex.Plus.quasiIso_iff]
  change QuasiIso ((F.mapHomologicalComplex _).map f.hom)
  infer_instance

def termComp :
    (F ⋙ G).mapCochainComplexPlus ≅ F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus :=
  Iso.refl _

instance : NatTrans.CommShift (termComp F G).hom ℤ :=
  NatTrans.CommShift.of_comp_faithful (ObjectProperty.ι _) (by
    have eq : Functor.whiskerRight (termComp F G).hom (CochainComplex.Plus.ι B) =
        (F ⋙ G).mapCochainComplexPlusCompι.hom ≫
        Functor.whiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight F.mapCochainComplexPlusCompι.inv _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ G.mapCochainComplexPlusCompι.inv ≫
        (Functor.associator _ _ _).inv := by
      ext K i
      simp [termComp]
    rw [eq]
    infer_instance)

def compositeUnit :
    (F ⋙ G).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight (termComp F G).hom _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

instance : NatTrans.CommShift (compositeUnit F G) ℤ := by
  unfold compositeUnit
  infer_instance

lemma compositeUnit_app (K : CochainComplex.Plus C) :
    (compositeUnit F G).app K =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  simp only [compositeUnit,termComp,NatTrans.comp_app,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Iso.refl_hom,NatTrans.id_app,Category.id_comp,Category.comp_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

instance composite_exact [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (compositeUnit F G) (CochainComplex.Plus.quasiIso C) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (F ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  rw [compositeUnit_app]
  have := exact_unit_iso G
  dsimp
  infer_instance


end IsoComm.V23.Integral

