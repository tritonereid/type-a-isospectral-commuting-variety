import Proof.V24LayerChain

/-! # Restriction along nested open immersions on bounded-below derived categories -/

noncomputable section
namespace IsoComm.V23.Induction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 92000
open Restriction

variable {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z)
  [IsOpenImmersion i] [IsOpenImmersion j]

def iter :
    res j ⋙ res i ≅ res (i ≫ j) :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Integral.exactIso (restrictFunctor i)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Integral.exactIso (restrictFunctor j)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso (restrictFunctor j)
        (restrictFunctor i)) ≪≫
      Integral.exactIso (restrictFunctor j ⋙ restrictFunctor i) ≪≫
      Functor.isoWhiskerRight (DerivedOpen.changeIso (restrictFunctorComp i j)).symm _)

def idIso (Z : Scheme.{0}) : res (𝟙 Z) ≅ 𝟭 _ :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
    (Functor.isoWhiskerRight (DerivedOpen.changeIso restrictFunctorId) _ ≪≫
      (Integral.exactIso (𝟭 Z.Modules)).symm ≪≫
      Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryIdIso Z.Modules) ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

def rewriteRes {u v : X ⟶ Y} [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) :
    res u ≅ res v := by subst v; exact Iso.refl _

def succession {t : X ⟶ Z} [IsOpenImmersion t] (h : i ≫ j = t) :
    res j ⋙ res i ≅ res t := iter i j ≪≫ rewriteRes h

def resEquiv (e : X ≅ Y) :
    DerivedCategory.Plus Y.Modules ≌ DerivedCategory.Plus X.Modules :=
  CategoryTheory.Equivalence.mk (res e.hom) (res e.inv)
    (succession e.inv e.hom e.inv_hom_id ≪≫ idIso Y).symm
    (succession e.hom e.inv e.hom_inv_id ≪≫ idIso X)

theorem resFull (e : X ≅ Y) : (res e.hom).Full :=
  inferInstanceAs (resEquiv e).functor.Full

end IsoComm.V23.Induction
