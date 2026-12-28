import Proof.V23SheafCoh

/-! # Naturality of cohomology under affine realization -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}}

section
variable {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (a : ℤ)

def naturalH :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B _ a ≅
      HomologicalComplex.homologyFunctor A (.up ℤ) a ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc a).mapHomologyIso F) (fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ a).map f) F)

def derivedH :
    F.mapDerivedCategory ⋙ homologyFunctor _ a ≅ homologyFunctor _ a ⋙ F :=
  (CategoryTheory.Localization.fullyFaithfulWhiskeringLeft Q
    (HomologicalComplex.quasiIso A (.up ℤ)) B).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight F.mapDerivedCategoryFactors (homologyFunctor _ a) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ (homologyFunctorFactors _ a) ≪≫
      naturalH F a ≪≫ isoWhiskerRight (homologyFunctorFactors _ a).symm F ≪≫
      Functor.associator _ _ _)
end

variable {K L : Complex R}

abbrev associated (K : Complex R) := Q.obj (sheafify K)

def send (f : image K ⟶ image L) : associated K ⟶ associated L :=
  (realizeIso K).inv ≫ (realize R).map f ≫ (realizeIso L).hom

def sendIso (e : image K ≅ image L) : associated K ≅ associated L :=
  (realizeIso K).symm ≪≫ (realize R).mapIso e ≪≫ realizeIso L

def transport (a : ℤ) (K : Complex R) :
    (homologyFunctor _ a).obj (associated K) ≅
      tilde ((homologyFunctor _ a).obj (image K)) :=
  (homologyFunctor _ a).mapIso (realizeIso K).symm ≪≫
    (derivedH (tilde.functor R) a).app _

theorem transport_natural (a : ℤ) (f : image K ⟶ image L) :
    (homologyFunctor _ a).map (send f) ≫ (transport a L).hom =
      (transport a K).hom ≫ tilde.map ((homologyFunctor _ a).map f) := by
  simp only [send,transport,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,
    Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((homologyFunctor _ a).map (realizeIso L).hom),
    ← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  exact congrArg ((homologyFunctor _ a).map (realizeIso K).inv ≫ ·)
    ((derivedH (tilde.functor R) a).hom.naturality f)

end IsoComm.V23.Affine
