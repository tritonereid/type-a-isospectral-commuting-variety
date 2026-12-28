import Proof.V19CovProcesiMain
import Proof.V19DepthModAffine

/-!
# Restriction of a direct image algebra along an open immersion
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



variable {X Y Z W : Scheme.{0}} {i : X ⟶ Y} {f : Z ⟶ X} {g : W ⟶ Y} {F : Z ⟶ W}
    [IsOpenImmersion f] [IsOpenImmersion g] (H : IsPullback F f g i)

def openBaseChange (V : W.Opens) :
    Γ(X, i ⁻¹ᵁ g ''ᵁ V) ≅ Γ(Z, F ⁻¹ᵁ V) :=
  X.presheaf.mapIso (eqToIso
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H V)).op ≪≫
      f.appIso (F ⁻¹ᵁ V)

include H in
lemma open_le (V : W.Opens) : F ⁻¹ᵁ V ≤ f ⁻¹ᵁ i ⁻¹ᵁ g ''ᵁ V := by
  rw [← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H,
    Scheme.Hom.preimage_image_eq]

lemma openBaseChange_hom (V : W.Opens) :
    (openBaseChange H V).hom = f.appLE _ _ (open_le H V) := by
  rw [openBaseChange,Iso.trans_hom,Functor.mapIso_hom,Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

lemma openBaseChange_scalar (V : W.Opens) :
    (g.appIso V).inv ≫ i.app (g ''ᵁ V) ≫ (openBaseChange H V).hom = F.app V := by
  rw [Iso.inv_comp_eq,Scheme.Hom.appIso_hom',openBaseChange_hom,← Scheme.Hom.comp_appLE,
    Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  exact congr_appLE H.w.symm _ _ _ _

lemma openBaseChange_natural {V V' : W.Opens} (_h : V ≤ V')
    (hX : i ⁻¹ᵁ g ''ᵁ V ≤ i ⁻¹ᵁ g ''ᵁ V') (hZ : F ⁻¹ᵁ V ≤ F ⁻¹ᵁ V') :
    X.presheaf.map (homOfLE hX).op ≫ (openBaseChange H V).hom =
      (openBaseChange H V').hom ≫ Z.presheaf.map (homOfLE hZ).op := by
  rw [openBaseChange_hom,openBaseChange_hom,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

def openHom : (direct i).restrict g ⟶ direct F where
  val.app V := ModuleCat.ofHom (X := Γ((direct i).restrict g, V.unop)) (Y := Γ(direct F, V.unop))
    (R := Γ(W, V.unop))
   ({ toFun := fun x => (openBaseChange H V.unop).hom x
      map_add' := map_add (openBaseChange H V.unop).hom.hom
      map_smul' := fun r x => by
        have h := DFunLike.congr_fun
          (congrArg CommRingCat.Hom.hom (openBaseChange_scalar H V.unop)) r
        exact (map_mul (openBaseChange H V.unop).hom.hom
          (i.app _ ((g.appIso V.unop).inv r)) x).trans
          (congrArg (· * (openBaseChange H V.unop).hom x) h) } :
      Γ((direct i).restrict g, V.unop) →ₗ[Γ(W, V.unop)] Γ(direct F, V.unop))
  val.naturality := by
    intro V V' φ
    ext x
    have hX := ((TopologicalSpace.Opens.map i.base).map (g.opensFunctor.map φ.unop)).le
    have hZ := ((TopologicalSpace.Opens.map F.base).map φ.unop).le
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (openBaseChange_natural H φ.unop.le hX hZ)) x

instance isIso_openHom : IsIso (openHom H) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (openBaseChange H V).hom)

def openIso : (direct i).restrict g ≅ direct F := asIso (openHom H)

end IsoComm.V19.Hilb.Procesi
