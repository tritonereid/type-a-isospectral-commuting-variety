import Proof.V24TautColumn
import Proof.V19CxFinite

/-!
# The marked transform in degree zero

The isomorphism is induced by chartwise polynomial pullback and is
natural in the face poset. In particular the arrow obtained by marking
a spectator is restriction to the corresponding reduced polygraph.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open CategoryTheory HomologicalComplex DerivedCategory V19.Hyper
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Single
variable {A : Type} [CommRing A] {M N : ModuleCat.{0} A}

def zeroExtension (M : ModuleCat.{0} A) :
    ((CochainComplex.single₀ _).obj M).extend ComplexShape.embeddingUpNat ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M :=
  extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl

lemma zeroExtension_natural (f : M ⟶ N) :
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map f ≫ (zeroExtension N).inv =
      (zeroExtension M).inv ≫ extendMap ((CochainComplex.single₀ _).map f)
        ComplexShape.embeddingUpNat := by
  apply from_single_hom_ext
  simp only [comp_f,zeroExtension,extendSingleIso_inv_f,single_map_f_self,
    extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = 0 from rfl),Category.assoc,
    Iso.inv_hom_id_assoc,CochainComplex.single₀ObjXSelf,Iso.refl_inv]
  simp

def atOrigin (M : ModuleCat.{0} A) :
    (singleFunctor _ 0).obj M ≅ image ((CochainComplex.single₀ _).obj M) :=
  Q.mapIso (zeroExtension M).symm

lemma atOrigin_natural (f : M ⟶ N) :
    (singleFunctor _ 0).map f ≫ (atOrigin N).hom =
      (atOrigin M).hom ≫ imageMap ((CochainComplex.single₀ _).map f) := by
  have he := congrArg Q.map (zeroExtension_natural f)
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at he
  exact he

end Single

def transform (n : ℕ) (D : Finset (Fin m)) :
    (singleFunctor _ 0).obj (faceModule n D) ≅ image (markedComplex n D) := by
  have := (iso_iff _).mpr (compare_quasiIso n D)
  exact atOrigin (faceModule n D) ≪≫ asIso (imageMap (compare n D))

theorem transform_natural (n : ℕ) (h : D ⊆ E) :
    (singleFunctor _ 0).map (restriction n h) ≫ (transform n E).hom =
      (transform n D).hom ≫ imageMap (addMarks n h) := by
  simp only [transform,Iso.trans_hom,asIso_hom,Category.assoc]
  rw [← Category.assoc,atOrigin_natural,Category.assoc,← imageMap_comp,
    compare_comm,imageMap_comp]

theorem reduced (n : ℕ) (D : Finset (Fin m)) : IsReduced (PolyFace n D) :=
  polyFace_reduced n D

end IsoComm.V23.Taut
