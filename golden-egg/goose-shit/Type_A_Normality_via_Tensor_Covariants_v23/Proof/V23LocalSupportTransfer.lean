import Proof.V23LocalSupportComparison
import Proof.V23LocalSupportDegrees
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Comparing a derived functor through exact changes of category -/

noncomputable section
namespace IsoComm.V23.Support.Transfer
open CategoryTheory CategoryTheory.Limits DerivedCategory V19.Cech.Balance
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]

abbrev run (G : D ⥤ D) [G.Additive] (K : CochainComplex.Plus D) : DerivedCategory D :=
  DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (A : D ⥤ E) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (G : D ⥤ D) [G.Additive] (T : E ⥤ E) [T.Additive]

omit [EnoughInjectives C] [EnoughInjectives E] in
private def runIso {K L : CochainComplex.Plus C} (i : K ⟶ L) (hi : QuasiIso i.hom) :
    run G (F.mapCochainComplexPlus.obj K) ≅ run G (F.mapCochainComplexPlus.obj L) := by
  let q := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)
  have : IsIso q :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso D) _
      (HomologicalComplex.quasiIso_map_of_preservesHomology i.hom F)
  exact DerivedCategory.Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso (asIso q))

private def singleton (M : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj M,0,inferInstance⟩

omit [EnoughInjectives C] [EnoughInjectives E] in
private def singleIso (M : C) :
    run G (F.mapCochainComplexPlus.obj (singleton M)) ≅
      onSingle G (F.obj M) := by
  let e := Q.mapIso ((F.mapCochainComplexSingleFunctor 0).app M)
  exact DerivedCategory.Plus.ι.mapIso
    (G.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.ι.preimageIso e))

omit [EnoughInjectives C] [EnoughInjectives E] in
private def onModel (K : CochainComplex.Plus D) [IsIso (G.rightDerivedFunctorPlusUnit.app K)] :
    run G K ≅ Q.obj ((G.mapHomologicalComplex _).obj K.obj) :=
  DerivedCategory.Plus.ι.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app K)).symm

variable {P : D → Prop} (hg : Coresolving P G)
  (hf : ∀ I, Injective I → P (F.obj I))
  (ha : ∀ I, Injective I → Injective (A.obj (F.obj I)))
  (e : (F ⋙ G) ⋙ A ≅ (F ⋙ A) ⋙ T)

omit [EnoughInjectives C] [EnoughInjectives D] in
private lemma onInjective (K : CochainComplex.Plus E) (h : ∀ a, Injective (K.obj.X a)) :
    IsIso (T.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject E) ℤ := HomologicalComplex.liftObjectProperty _ K.obj h
  obtain ⟨n,hn⟩ := K.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι E).mapCochainComplexPlus.obj ⟨L,n,hL⟩)))

include hg hf ha e in
/-- The square compares the two actual right derived functors on every
bounded below complex. The upper and lower horizontal functors are exact. -/
theorem total (K : CochainComplex.Plus C) :
    Nonempty (A.mapDerivedCategory.obj (run G (F.mapCochainComplexPlus.obj K)) ≅
      run T ((F ⋙ A).mapCochainComplexPlus.obj K)) := by
  obtain ⟨n,hn⟩ := K.property
  obtain ⟨J,_,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  have hI (a : ℤ) : Injective (I.obj.X a) := inferInstanceAs (Injective (J.obj.X a).obj)
  have : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj I)) :=
    hg.isIso_unit _ fun a => hf _ (hI a)
  have : IsIso (T.rightDerivedFunctorPlusUnit.app ((F ⋙ A).mapCochainComplexPlus.obj I)) :=
    onInjective T _ fun a => ha _ (hI a)
  exact ⟨A.mapDerivedCategory.mapIso (runIso F G i hi ≪≫ onModel G _) ≪≫
    A.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex e (.up ℤ)).app I.obj) ≪≫
    (runIso (F ⋙ A) T i hi ≪≫ onModel T _).symm⟩

include hg hf ha e in
theorem single (M : C) :
    Nonempty (A.mapDerivedCategory.obj (onSingle G (F.obj M)) ≅
      onSingle T (A.obj (F.obj M))) := by
  obtain ⟨z⟩ := total F A G T hg hf ha e (singleton M)
  exact ⟨A.mapDerivedCategory.mapIso (singleIso F G M).symm ≪≫ z ≪≫ singleIso (F ⋙ A) T M⟩

omit [EnoughInjectives C] [EnoughInjectives E] in
private def stalkCohomology (M : D) (d : ℕ) :
    (homologyFunctor _ (d : ℤ)).obj (A.mapDerivedCategory.obj (onSingle G M)) ≅
      A.obj ((G.rightDerived d).obj M) := by
  let I := injectiveResolution M
  let K := (G.mapHomologicalComplex _).obj I.cochainComplex
  let j := injectiveComparison G I
  exact (homologyFunctor _ (d : ℤ)).mapIso
      (A.mapDerivedCategory.mapIso j.symm ≪≫ A.mapDerivedCategoryFactors.app K) ≪≫
    (homologyFunctorFactors _ (d : ℤ)).app _ ≪≫ (K.sc (d : ℤ)).mapHomologyIso A ≪≫
    A.mapIso (((homologyFunctorFactors _ (d : ℤ)).app K).symm ≪≫
      (homologyFunctor _ (d : ℤ)).mapIso j ≪≫ onSingleCohomology G M d)

include hg hf ha e in
theorem degree (M : C) (d : ℕ) :
    Nonempty (A.obj ((G.rightDerived d).obj (F.obj M)) ≅
      (T.rightDerived d).obj (A.obj (F.obj M))) := by
  obtain ⟨z⟩ := single F A G T hg hf ha e M
  exact ⟨(stalkCohomology A G (F.obj M) d).symm ≪≫
    (homologyFunctor _ (d : ℤ)).mapIso z ≪≫ onSingleCohomology T (A.obj (F.obj M)) d⟩

end IsoComm.V23.Support.Transfer
