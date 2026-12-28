import Proof.V24SingleMarkExact
import Proof.V23GeometricPull

/-! # Trivializing a sheaf by a section generating on every chart -/

noncomputable section
namespace IsoComm.V23.SingleMark
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  V19.Hilb.Affine V19.Hilb.Affine.Descent Scheme.Modules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000


open V19.Cech.Direct V19.Hilb.Glued

variable {X : Scheme.{0}} {M : X.Modules}

abbrev structureModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit.{0} X.ringCatSheaf

def sectionMorph (s : Γ(M,⊤)) : structureModule X ⟶ M :=
  M.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun V => raw M (show V.unop ≤ ⊤ from le_top) s) fun U _ f =>
      raw_raw M (show U.unop ≤ ⊤ from le_top) (leOfHom f.unop) s)

lemma sectionMorph_app (s : Γ(M,⊤)) (V : X.Opens) (r : Γ(X,V)) :
    (sectionMorph s).app V r = r • raw M (show V ≤ ⊤ from le_top) s := rfl

variable {B : CommRingCat.{0}} (j : Spec B ⟶ X) [IsOpenImmersion j]

def ringSections : B ≅ Γ(X, j ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso B).symm ≪≫ (j.appIso ⊤).symm

lemma ring_smul (r : B) (x : Sec j M) :
    r • x = (ringSections j).hom r • (show Γ(M,j ''ᵁ ⊤) from x) :=
  spec_smul (M.restrict j) r x

lemma sectionMorph_chart (s : Γ(M,⊤)) (e : B ≃ₗ[B] Sec j M)
    (he : e 1 = raw M (show j ''ᵁ ⊤ ≤ ⊤ from le_top) s) (r : B) :
    (sectionMorph s).app (j ''ᵁ ⊤) ((ringSections j).hom r) = e r := by
  rw [sectionMorph_app,← he,← ring_smul,← _root_.map_smul,smul_eq_mul,mul_one]

lemma affine_iso {N : (Spec B).Modules} {F : (Spec B).Modules}
    [N.IsQuasicoherent] [F.IsQuasicoherent] (f : N ⟶ F)
    (h : Function.Bijective (moduleSpecΓFunctor.map f)) : IsIso f := by
  have := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have w : (tilde.functor B).map (moduleSpecΓFunctor.map f) ≫ F.fromTildeΓ =
      N.fromTildeΓ ≫ f := fromTildeΓNatTrans.naturality f
  exact IsIso.of_isIso_fac_left w.symm

lemma trivialize_chart [M.IsQuasicoherent] (s : Γ(M,⊤)) (e : B ≃ₗ[B] Sec j M)
    (he : e 1 = raw M (show j ''ᵁ ⊤ ≤ ⊤ from le_top) s) :
    IsIso ((restrictFunctor j).map (sectionMorph s)) := by
  have : ((restrictFunctor j).obj (structureModule X)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf).prop_of_iso
      (restrictUnitIso j).symm ((isQuasicoherent_iff_isIso_fromTildeΓ _).mpr inferInstance)
  apply affine_iso
  have h : Function.Bijective ((sectionMorph s).app (j ''ᵁ ⊤) ∘ (ringSections j).hom) := by
    have eq : (sectionMorph s).app (j ''ᵁ ⊤) ∘ (ringSections j).hom = e :=
      funext (sectionMorph_chart j s e he)
    rw [eq]
    exact e.bijective
  exact ((ConcreteCategory.bijective_of_isIso (ringSections j).hom).of_comp_iff ((sectionMorph s).app (j ''ᵁ ⊤))).mp h


end IsoComm.V23.SingleMark
