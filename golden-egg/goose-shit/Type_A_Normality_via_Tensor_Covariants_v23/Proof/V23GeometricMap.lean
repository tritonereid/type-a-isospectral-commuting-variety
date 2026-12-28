import Proof.V23GeometricSections

/-!
# Descent of compatible chart maps

An operator on the intersection modules descends to the actual sheaf.
Its action on each affine section module is the original operator.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent.Cartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {d : ℕ} {C : Atlas d} {D E : Cartesian C} {i j k : Patch d}

structure Morphism (D E : Cartesian C) where
  app : ∀ i : Patch d, D.obj i →ₗ[C.B i.val] E.obj i
  natural : ∀ {i j : Patch d} (h : i ≤ j) (x : D.obj i),
    app j (D.step h x) = E.step h (app i x)

namespace Morphism
variable (f : Morphism D E)

def blockMap (i : Patch d) : D.block i ⟶ E.block i :=
  (pushforward (chart C i)).map (tilde.map (ModuleCat.ofHom (f.app i)))

lemma blockMap_gen (i : Patch d) (x : D.obj i) :
    (f.blockMap i).app ⊤ (gen (D.obj i) x) = gen (E.obj i) (f.app i x) := by
  have h := tilde.toTildeΓNatIso.hom.naturality (ModuleCat.ofHom (f.app i))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.symm) x

def naturalTransformation : D.diagram ⟶ E.diagram where
  app := f.blockMap
  naturality := by
    intro i j h
    refine D.block_ext E (leOfHom h) ?_
    intro x
    change (D.arrow (leOfHom h) ≫ f.blockMap j).app ⊤ _ =
      (f.blockMap i ≫ E.arrow (leOfHom h)).app ⊤ _
    rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
      D.arrow_gen,f.blockMap_gen,f.blockMap_gen,E.arrow_gen,f.natural]

def descend : D.glue ⟶ E.glue := lim.map f.naturalTransformation

lemma descend_proj (i : Patch d) : f.descend ≫ E.proj i = D.proj i ≫ f.blockMap i :=
  limit.map_π f.naturalTransformation i

theorem on_sections (i : Patch d) (x : Sec (chart C i) D.glue) :
    E.sections i (f.descend.app (domain C i) x) = f.app i (D.sections i x) := by
  apply gen_injective
  apply E.chart_injective i
  rw [← E.proj_sections,← ConcreteCategory.comp_apply,← Hom.comp_app,
    f.descend_proj,Hom.comp_app,ConcreteCategory.comp_apply,D.proj_sections,
    app_along,f.blockMap_gen]

end Morphism
end IsoComm.V19.Hilb.Affine.Descent.Cartesian
