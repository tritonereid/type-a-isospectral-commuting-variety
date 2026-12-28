import Proof.V24IntegralDerivedMap
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Deriving the geometric action

We derive the maps induced on inverse image and direct image separately.
An equivalence of module categories preserves injectives, which makes
the comparison for transport followed by direct image invertible.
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
    {F : C ⥤ D} {G : D ⥤ B} {S : D ⥤ D} {T : B ⥤ B}
    [F.Additive] [G.Additive] [S.Additive] [T.Additive]

lemma unit_injective (G : D ⥤ B) [G.Additive] (K : CochainComplex.Plus D)
    (h : ∀ i, Injective (K.obj.X i)) : IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject D) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj h
  obtain ⟨i,hi⟩ := K.property
  have hl : L.IsStrictlyGE i := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hi
  exact inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι D).mapCochainComplexPlus.obj ⟨L,i,hl⟩)))

theorem composite_injective (S : D ⥤ D) (G : D ⥤ B) [S.Additive] [G.Additive]
    [S.PreservesInjectiveObjects] :
    (S.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (compositeUnit S G) (CochainComplex.Plus.quasiIso D) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (S ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  rw [compositeUnit_app]
  have hi := unit_injective G (S.mapCochainComplexPlus.obj
    ((InjectiveObject.ι D).mapCochainComplexPlus.obj K)) (fun i =>
      S.injective_obj_of_injective (K.obj.X i).property)
  dsimp
  infer_instance

variable (f : F ⟶ F ⋙ S)

/-- A transformation into a transported functor, on the derived category. -/
def derivedTwist :
    F.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ S.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans _ _ F.rightDerivedFunctorPlusUnit (compositeUnit F S)
    (CochainComplex.Plus.quasiIso C) (Functor.whiskerRight f.mapCochainComplexPlus _)

lemma derivedTwist_app (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (derivedTwist f).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (f.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          S.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  rw [← compositeUnit_app]
  exact Functor.rightDerivedNatTrans_app _ _ F.rightDerivedFunctorPlusUnit (compositeUnit F S)
    (CochainComplex.Plus.quasiIso C) (Functor.whiskerRight f.mapCochainComplexPlus _) K

variable [EnoughInjectives B] [S.PreservesInjectiveObjects] (w : S ⋙ G ⟶ G ⋙ T)

/-- Derived comparison for the equivariant square over the target. -/
def derivedOver :
    S.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶
      G.rightDerivedFunctorPlus ⋙ T.rightDerivedFunctorPlus := by
  have := composite_injective S G
  exact Functor.rightDerivedNatTrans _ _ (compositeUnit S G) (compositeUnit G T)
    (CochainComplex.Plus.quasiIso D) (Functor.whiskerRight w.mapCochainComplexPlus _)

lemma derivedOver_app (K : CochainComplex.Plus D) :
    (compositeUnit S G).app K ≫ (derivedOver w).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (w.mapCochainComplexPlus.app K) ≫
        (compositeUnit G T).app K := by
  have := composite_injective S G
  exact Functor.rightDerivedNatTrans_app _ _ (compositeUnit S G) (compositeUnit G T)
    (CochainComplex.Plus.quasiIso D) (Functor.whiskerRight w.mapCochainComplexPlus _) K


end IsoComm.V23.Integral

