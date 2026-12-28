import Proof.V24AdjMaps

/-! # The two triangle identities on cochain models -/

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

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

lemma left_model (K : CochainComplex.Plus C) :
    L.rightDerivedFunctorPlus.map ((unit e).app (DerivedCategory.Plus.Q.obj K)) ≫
      (counit e).app (L.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) = 𝟙 _ := by
  let u := L.rightDerivedFunctorPlusUnit.app K
  have := exact_unit_iso L
  have nat :
      L.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlus.map u) ≫ (counit e).app _ =
        (counit e).app _ ≫ u := (counit e).naturality u
  have nat' :
      DerivedCategory.Plus.Q.map (L.mapCochainComplexPlus.map (e.unit.mapCochainComplexPlus.app K)) ≫
          L.rightDerivedFunctorPlusUnit.app _ =
        u ≫ L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (e.unit.mapCochainComplexPlus.app K)) :=
    L.rightDerivedFunctorPlusUnit.naturality _
  have fac := counit_app e (L.mapCochainComplexPlus.obj K)
  rw [compositeUnit_app,Category.assoc] at fac
  erw [← cancel_epi u,Category.comp_id,unit_app,compositeUnit_app,Functor.map_comp,
    Functor.map_comp, Category.assoc (L.rightDerivedFunctorPlus.map _),
    Category.assoc (L.rightDerivedFunctorPlus.map _),nat,
    ← Category.assoc u,← nat',Category.assoc (DerivedCategory.Plus.Q.map _),
    ← Category.assoc (L.rightDerivedFunctorPlus.map _) _ u,
    ← Category.assoc (L.rightDerivedFunctorPlusUnit.app _) _ u,fac,← Category.assoc,← Functor.map_comp,left_term,CategoryTheory.Functor.map_id,Category.id_comp]

lemma right_model (K : CochainComplex.Plus D) [IsIso (G.rightDerivedFunctorPlusUnit.app K)] :
    (unit e).app (G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≫
      G.rightDerivedFunctorPlus.map ((counit e).app (DerivedCategory.Plus.Q.obj K)) = 𝟙 _ := by
  let v := G.rightDerivedFunctorPlusUnit.app K
  have nat :
      v ≫ (unit e).app _ = (unit e).app _ ≫
        G.rightDerivedFunctorPlus.map (L.rightDerivedFunctorPlus.map v) :=
    (unit e).naturality v
  have nat' :
      DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map (e.counit.mapCochainComplexPlus.app K)) ≫
          v = G.rightDerivedFunctorPlusUnit.app _ ≫
            G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
              (e.counit.mapCochainComplexPlus.app K)) :=
    G.rightDerivedFunctorPlusUnit.naturality _
  have fac := counit_app e K
  rw [compositeUnit_app,Category.assoc] at fac
  erw [← cancel_epi v,Category.comp_id,← Category.assoc,nat,unit_app,compositeUnit_app,
    Category.assoc, Category.assoc, Category.assoc,← Functor.map_comp,← Functor.map_comp,fac,
    ← nat', ← Category.assoc,← Functor.map_comp,right_term,CategoryTheory.Functor.map_id,Category.id_comp]

end IsoComm.V23.DerivedOpen
