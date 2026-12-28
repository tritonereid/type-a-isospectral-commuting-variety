import Proof.V19CxBalancePlus

/-!
# Naturality of the Hom comparisons on projective and injective resolutions
-/

noncomputable section
namespace IsoComm.V19.Cech.Balance
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open scoped Classical
universe u v
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (R : Type) [CommRing R] [Linear R C]
variable {K L M N : CochainComplex C ℤ}


variable {X Y Z : C}

def projMap (A : ChainComplex C ℕ) (f : Y ⟶ Z) :
    A.linearYonedaObj R Y ⟶ A.linearYonedaObj R Z where
  f i := ModuleCat.ofHom (Linear.rightComp R (A.X i) f)
  comm' i j _ := by
    ext z : 2
    exact (Category.assoc (A.d j i) z f).symm

lemma fromSingle_natural (X : C) (f : K ⟶ L) :
    (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex _).map f ≫
      (fromSingle R X L).hom =
      (fromSingle R X K).hom ≫ post R _ f := by
  ext i z : 3
  exact Cochain.fromSingleMk_postcomp (K:=K) (X:=X) z (zero_add i) f

lemma projMap_natural (A : ChainComplex C ℕ) (f : Y ⟶ Z) :
    projMap R A f ≫ (A.linearYonedaObjIso R Z).hom =
      (A.linearYonedaObjIso R Y).hom ≫
        restrictionMap (post R (A.extend ComplexShape.embeddingDownNat)
          ((CochainComplex.singleFunctor C 0).map f)) ComplexShape.embeddingUpNat := by
  ext i z : 3
  change (A.linearYonedaObjXIso R Z i i rfl).hom (z ≫ f) =
    (post R _ ((CochainComplex.singleFunctor C 0).map f)).f i
      ((A.linearYonedaObjXIso R Y i i rfl).hom z)
  erw [A.linearYonedaObjXIso_hom_apply R Z (-i) i i _ rfl (by lia),
    A.linearYonedaObjXIso_hom_apply R Y (-i) i i _ rfl (by lia)]
  rw [← Category.assoc]
  exact (congrArg (_ • ·) (Cochain.toSingleMk_postcomp _ _ f)).trans
    (by erw [Units.smul_def,Units.smul_def,map_zsmul]; rfl)

lemma extend_natural (A : ChainComplex C ℕ) (f : Y ⟶ Z) :
    extendMap (projMap R A f) ComplexShape.embeddingUpNat ≫ (A.extendLinearYonedaObjIso R Z).hom =
      (A.extendLinearYonedaObjIso R Y).hom ≫ post R (A.extend ComplexShape.embeddingDownNat)
          ((CochainComplex.singleFunctor C 0).map f) := by
  let u := post R (A.extend ComplexShape.embeddingDownNat) ((CochainComplex.singleFunctor C 0).map f)
  dsimp only [ChainComplex.extendLinearYonedaObjIso,Iso.trans_hom,Functor.mapIso_hom,asIso_hom]
  change (ComplexShape.embeddingUpNat.extendFunctor _).map (projMap R A f) ≫ _ = _
  rw [← Functor.map_comp_assoc,projMap_natural,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (ιStupidTrunc_naturality u ComplexShape.embeddingUpNat)

end IsoComm.V19.Cech.Balance

