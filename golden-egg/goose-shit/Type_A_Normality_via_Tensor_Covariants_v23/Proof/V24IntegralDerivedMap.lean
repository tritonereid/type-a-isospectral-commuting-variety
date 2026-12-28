import Proof.V24IntegralDerived

/-!
# Deriving a natural transformation between two composites

We use the universal property of the right derived functor. This gives
naturality for all morphisms of complexes, including morphisms of the
derived category, and compatibility with translation.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000

variable {C D A B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} A] [Category.{0} B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives A]
    {F : C ⥤ D} {G : D ⥤ B} {P : C ⥤ A} {E : A ⥤ B}
    [F.Additive] [G.Additive] [P.Additive] [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (τ : P ⋙ E ⟶ F ⋙ G)

def derivedMap :
    P.rightDerivedFunctorPlus ⋙ E.rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans _ _ (compositeUnit P E) (compositeUnit F G)
    (CochainComplex.Plus.quasiIso C) (Functor.whiskerRight τ.mapCochainComplexPlus _)

instance : (derivedMap τ).CommShift ℤ := by
  unfold derivedMap
  infer_instance

lemma derivedMap_app (K : CochainComplex.Plus C) :
    (compositeUnit P E).app K ≫ (derivedMap τ).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  rw [← compositeUnit_app]
  exact Functor.rightDerivedNatTrans_app _ _ (compositeUnit P E) (compositeUnit F G)
    (CochainComplex.Plus.quasiIso C) (Functor.whiskerRight τ.mapCochainComplexPlus _) K

omit [EnoughInjectives C] in
lemma plus_inverts {K L : CochainComplex.Plus C} (f : K ⟶ L) (hf : QuasiIso f.hom) :
    IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hf

lemma derivedMap_iso (K : CochainComplex.Plus C) (L : CochainComplex.Plus D)
    (φ : F.mapCochainComplexPlus.obj K ⟶ L) (hφ : QuasiIso φ.hom)
    [IsIso (P.rightDerivedFunctorPlusUnit.app K)]
    [IsIso (F.rightDerivedFunctorPlusUnit.app K)]
    [IsIso (G.rightDerivedFunctorPlusUnit.app L)]
    (hq : QuasiIso ((τ.mapCochainComplexPlus.app K).hom ≫
        (G.mapHomologicalComplex _).map φ.hom)) :
    IsIso ((derivedMap τ).app (DerivedCategory.Plus.Q.obj K)) := by
  have hi : IsIso ((compositeUnit P E).app K) := by
    have := exact_unit_iso E
    rw [compositeUnit_app]
    infer_instance
  have hj := plus_inverts φ hφ
  have hs := plus_inverts
    (τ.mapCochainComplexPlus.app K ≫ G.mapCochainComplexPlus.map φ) hq
  erw [← isIso_comp_left_iff ((compositeUnit P E).app K), derivedMap_app,
    ← Category.assoc, isIso_comp_right_iff,
    ← isIso_comp_right_iff _ (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ)),
    Category.assoc,← G.rightDerivedFunctorPlusUnit.naturality φ,CategoryTheory.Functor.comp_map,
    ← Category.assoc,← CategoryTheory.Functor.map_comp]
  infer_instance


end IsoComm.V23.Integral

