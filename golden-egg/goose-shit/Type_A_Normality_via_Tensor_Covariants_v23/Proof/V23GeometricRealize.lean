import Proof.V23GeometricAttach

/-!
# Uniqueness of a quasi-coherent realization

A quasi-coherent sheaf with the prescribed affine sections and restriction
maps is canonically isomorphic to the descended sheaf. The isomorphism
induces exactly the given affine identifications.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent.Cartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {d : ℕ} {C : Atlas d} {D : Cartesian C} {i j : Patch d}

lemma chart_mono (C : Atlas d) (h : i ≤ j) : domain C j ≤ domain C i := by
  have := Diagram.openInclusion C h i.property
  exact range_mono (f:=CommRingCat.ofHom (C.step h)) (C.chart_comp h i.property j.property)

lemma block_injective (D : Cartesian C) (h : i ≤ j) :
    Function.Injective (along (D.block j) (chart_mono C h)) := by
  let a := chart C j
  have hj : a ⁻¹ᵁ domain C j = ⊤ := a.preimage_image_eq ⊤
  have hi : a ⁻¹ᵁ domain C i = ⊤ := top_unique (hj.ge.trans
    ((Opens.map a.base).map (homOfLE (chart_mono C h))).le)
  unfold along block direct
  rw [pushforward_obj_presheaf_map]
  have hi' : IsIso ((Opens.map a.base).map (homOfLE (chart_mono C h))) :=
    (show IsIso (eqToHom (hj.trans hi.symm)) from inferInstance)
  exact (ConcreteCategory.bijective_of_isIso _).1

structure Realization (D : Cartesian C) (M : C.scheme.Modules) where
  read : ∀ i : Patch d, Sec (chart C i) M ≃ₗ[C.B i.val] D.obj i
  natural : ∀ {i j : Patch d} (h : i ≤ j) (x : Sec (chart C i) M),
    read j (along M (chart_mono C h) x) = D.step h (read i x)

namespace Realization
variable {M : C.scheme.Modules} [M.IsQuasicoherent] (F : Realization D M)

def toBlock (i : Patch d) : M ⟶ D.block i :=
  attach (chart C i) (F.read i)

lemma toBlock_value (i : Patch d) (x : Sec (chart C i) M) :
    (F.toBlock i).app (domain C i) x = along (D.block i) le_top (gen (D.obj i) (F.read i x)) :=
  attach_top (chart C i) (F.read i) x

lemma compatible (h : i ≤ j) : F.toBlock i ≫ D.arrow h = F.toBlock j := by
  refine direct_ext_above (V:=D.obj j) (f:=F.toBlock i ≫ D.arrow h) (g:=F.toBlock j)
    (r:=CommRingCat.ofHom (C.step h)) (C.chart_comp h i.property j.property) ?_
  intro x
  apply D.block_injective h
  rw [Hom.comp_app,ConcreteCategory.comp_apply,F.toBlock_value,app_along,D.arrow_gen,
    along_along,← app_along,F.toBlock_value,F.natural]

private def ofComponents {A : Type*} [Category A] (G : Patch d ⥤ A) (X : A)
    (c : ∀ i, X ⟶ G.obj i)
    (h : ∀ {i j : Patch d} (g : i ≤ j), c i ≫ G.map (homOfLE g) = c j) : Cone G where
  pt := X
  π := {
    app := c
    naturality := fun _ _ g => (Category.id_comp _).trans (h (leOfHom g)).symm }

def cone : Cone D.diagram :=
  ofComponents D.diagram M F.toBlock (fun {_ _} h => F.compatible h)

def realize : M ⟶ D.glue := limit.lift D.diagram F.cone

lemma realize_proj (i : Patch d) : F.realize ≫ D.proj i = F.toBlock i :=
  limit.lift_π F.cone i

instance isIso_realize : IsIso F.realize := by
  apply check_atlas
  intro i
  let G := restrictFunctor (chart C i)
  have h : IsIso (G.map (D.proj i)) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    exact D.proj_iso i _ (Set.image_subset_range _ _)
  have h' : IsIso (G.map (F.toBlock i)) := attach_restrict _ (F.read i)
  exact IsIso.of_isIso_fac_right ((G.map_comp _ _).symm.trans (congrArg G.map (F.realize_proj i)))

def iso : M ≅ D.glue := asIso F.realize

theorem iso_value (i : Patch d) (x : Sec (chart C i) M) :
    D.sections i (F.iso.hom.app (domain C i) x) = F.read i x := by
  apply gen_injective
  apply D.chart_injective i
  rw [← D.proj_sections,iso,asIso_hom,← ConcreteCategory.comp_apply,← Hom.comp_app,
    F.realize_proj,F.toBlock_value]

end Realization
end IsoComm.V19.Hilb.Affine.Descent.Cartesian
