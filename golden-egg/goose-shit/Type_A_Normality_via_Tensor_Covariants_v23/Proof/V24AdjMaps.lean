import Proof.V24IntegralDerivedMap
/-! # Deriving an adjunction with exact left adjoint -/

noncomputable section
namespace IsoComm.V23.DerivedOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory Integral
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 70000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D]
    {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive] (e : L ⊣ G)

private instance id_derived :
    (𝟭 (DerivedCategory.Plus C)).IsRightDerivedFunctor
      (Functor.rightUnitor DerivedCategory.Plus.Q).inv
        (CochainComplex.Plus.quasiIso C) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ _

private def beforeUnit : DerivedCategory.Plus.Q ⟶ DerivedCategory.Plus.Q ⋙
    L.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight e.unit.mapCochainComplexPlus DerivedCategory.Plus.Q ≫ compositeUnit L G

def unit : 𝟭 _ ⟶ L.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc _ (Functor.rightUnitor DerivedCategory.Plus.Q).inv
    (CochainComplex.Plus.quasiIso _) _ (beforeUnit e)

lemma unit_app (K : CochainComplex.Plus C) :
    (unit e).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (e.unit.mapCochainComplexPlus.app K) ≫
        (compositeUnit L G).app K := by
  have h := Functor.rightDerived_fac_app (𝟭 _) (Functor.rightUnitor DerivedCategory.Plus.Q).inv
    (CochainComplex.Plus.quasiIso _) _ (beforeUnit e) K
  rw [Functor.rightUnitor_inv_app, Category.id_comp] at h
  exact h

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

def counit : G.rightDerivedFunctorPlus ⋙ L.rightDerivedFunctorPlus ⟶ 𝟭 _ :=
  Functor.rightDerivedDesc _ (compositeUnit G L) (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight e.counit.mapCochainComplexPlus DerivedCategory.Plus.Q)

lemma counit_app (K : CochainComplex.Plus D) :
    (compositeUnit G L).app K ≫ (counit e).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (e.counit.mapCochainComplexPlus.app K) :=
  Functor.rightDerived_fac_app _ (compositeUnit G L) (CochainComplex.Plus.quasiIso _) (𝟭 _)
    (Functor.whiskerRight e.counit.mapCochainComplexPlus DerivedCategory.Plus.Q) K

omit [EnoughInjectives C] [EnoughInjectives D] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
lemma left_term (K : CochainComplex.Plus C) :
    L.mapCochainComplexPlus.map (e.unit.mapCochainComplexPlus.app K) ≫
      e.counit.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  ext i
  exact e.left_triangle_components (K.obj.X i)

omit [EnoughInjectives C] [EnoughInjectives D] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
lemma right_term (K : CochainComplex.Plus D) :
    e.unit.mapCochainComplexPlus.app (G.mapCochainComplexPlus.obj K) ≫
      G.mapCochainComplexPlus.map (e.counit.mapCochainComplexPlus.app K) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  ext i
  exact e.right_triangle_components (K.obj.X i)

end IsoComm.V23.DerivedOpen
