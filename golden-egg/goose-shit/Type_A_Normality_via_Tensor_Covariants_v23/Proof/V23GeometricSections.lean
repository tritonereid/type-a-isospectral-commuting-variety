import Proof.V23GeometricDescent

/-! # The restriction maps of the descended sheaf -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent.Cartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {d : ℕ} {C : Atlas d} (D : Cartesian C) {i j k : Patch d}

abbrev domain (C : Atlas d) (i : Patch d) := chart C i ''ᵁ ⊤

lemma gen_sections (i : Patch d) (x : Sec (chart C i) D.glue) :
    gen (D.obj i) (D.sections i x) = (D.chartIso i).hom.app ⊤ x := by
  let V := D.obj i
  let y := moduleSpecΓFunctor.map (D.chartIso i).hom x
  change (tilde.isoTop V).hom ((tilde.isoTop V).inv y) = y
  rw [← ModuleCat.comp_apply,Iso.inv_hom_id]
  rfl

lemma gen_injective {R : CommRingCat.{0}} (V : ModuleCat R) :
    Function.Injective (gen V) :=
  ConcreteCategory.bijective_of_isIso (tilde.isoTop V).hom |>.1

lemma proj_sections (i : Patch d) (x : Sec (chart C i) D.glue) :
    (D.proj i).app (domain C i) x =
      along (D.block i) le_top (gen (D.obj i) (D.sections i x)) := by
  rw [D.gen_sections,chartIso,Iso.trans_hom,Hom.comp_app,asIso_hom,asIso_hom,
    restrictAdjunction_counit_app_app]
  unfold along block direct
  erw [pushforward_obj_presheaf_map,← ConcreteCategory.comp_apply,Category.assoc,
    ← (tilde (D.obj i)).presheaf.map_comp]
  change _ = ((D.proj i).app (domain C i) ≫ (tilde (D.obj i)).presheaf.map (𝟙 _)) x
  rw [(tilde (D.obj i)).presheaf.map_id]
  rfl

lemma chart_injective (i : Patch d) :
    Function.Injective (along (D.block i) (show domain C i ≤ ⊤ from le_top)) := by
  unfold along block direct
  rw [pushforward_obj_presheaf_map]
  have he : (chart C i) ⁻¹ᵁ domain C i = ⊤ := (chart C i).preimage_image_eq ⊤
  have hi : IsIso ((TopologicalSpace.Opens.map (chart C i).base).map
      (homOfLE (show domain C i ≤ ⊤ from le_top))) := by
    exact (show IsIso (eqToHom he) from inferInstance)
  exact (ConcreteCategory.bijective_of_isIso _).1

lemma app_along {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M,U)) :
    φ.app V (along M h x) = along N h (φ.app U x) :=
  congr($((φ.mapPresheaf.naturality (homOfLE h).op)).hom x)

lemma along_along {X : Scheme.{0}} (M : X.Modules) {U V W : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (x : Γ(M,U)) :
    along M k (along M h x) = along M (k.trans h) x :=
  (M.presheaf.map_comp_apply _ _ _).symm

lemma sections_natural (h : i ≤ j) (x : Sec (chart C i) D.glue) :
    letI := Diagram.openInclusion C h i.property
    D.sections j (openStep D.glue (f := CommRingCat.ofHom (C.step h))
      (C.chart_comp h i.property j.property) x) = D.step h (D.sections i x) := by
  have := Diagram.openInclusion C h i.property
  apply gen_injective
  apply D.chart_injective j
  rw [← D.proj_sections,openStep_apply,app_along,← D.proj_arrow h,Hom.comp_app,
    ConcreteCategory.comp_apply,D.proj_sections,app_along,D.arrow_gen,along_along]

end IsoComm.V19.Hilb.Affine.Descent.Cartesian
