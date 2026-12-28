import Proof.V23DetectionExact
import Proof.V23GeometricLift

/-! # Descent of a chartwise exact sequence and of summands of a test bundle -/
noncomputable section
namespace IsoComm.V23.Detection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Geometric
open V19.Hilb.Affine.Descent V19.Hilb.Affine.Descent.Cartesian
open scoped Classical
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {C : Atlas d} {D E F : Cartesian C}

lemma on_face (f : Morphism D E) (i : Patch d) (x : Sec (chart C i) D.glue) :
    E.sections i ((chartFunctor (chart C i)).map f.descend x) =
      f.app i (D.sections i x) := f.on_sections i x

lemma descend_zero (f : Morphism D E) (g : Morphism E F)
    (h : ∀ i, Function.Exact (f.app i) (g.app i)) : f.descend ≫ g.descend = 0 := by
  apply hom_ext_sections (E:=F)
  intro i x
  rw [Hom.comp_app,ConcreteCategory.comp_apply,g.on_sections,f.on_sections]
  change g.app i (f.app i (D.sections i x)) = F.sections i 0
  rw [map_zero]
  exact (h i _).mpr ⟨_,rfl⟩

lemma descend_exact (f : Morphism D E) (g : Morphism E F)
    (h : ∀ i, Function.Exact (f.app i) (g.app i)) :
    (ShortComplex.mk f.descend g.descend (descend_zero f g h)).Exact := by
  let A := ShortComplex.mk f.descend g.descend (descend_zero f g h)
  have : A.X₁.IsQuasicoherent := inferInstanceAs D.glue.IsQuasicoherent
  have : A.X₂.IsQuasicoherent := inferInstanceAs E.glue.IsQuasicoherent
  have : A.X₃.IsQuasicoherent := inferInstanceAs F.glue.IsQuasicoherent
  exact cover_exact (C:=C) A (by
    intro S hS
    let i : Patch d := ⟨S,hS⟩
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro y
    change (chartFunctor (chart C i)).map g.descend y = 0 ↔
      ∃ x, (chartFunctor (chart C i)).map f.descend x = y
    rw [← (F.sections i).injective.eq_iff,on_face,map_zero,h i]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(D.sections i).symm z,(E.sections i).injective ?_⟩
      rw [on_face,LinearEquiv.apply_symm_apply,hz]
    · rintro ⟨x,rfl⟩
      exact ⟨_,(on_face f i x).symm⟩)

def evaluateMap (i : Patch d) (z : Sec (chart C i) D.glue) :
    (D.glue ⟶ E.glue) →+ E.obj i where
  toFun f := E.sections i (f.app (domain C i) z)
  map_zero' := map_zero (E.sections i)
  map_add' _ _ := map_add (E.sections i) _ _

theorem descend_sum {κ : Type} [Fintype κ] (a : κ → Morphism D E) (b : κ → Morphism E D)
    (h : ∀ i (z : D.obj i), ∑ k, (b k).app i ((a k).app i z) = z) :
    ∑ k, (a k).descend ≫ (b k).descend = 𝟙 D.glue := by
  apply hom_ext_sections (E:=D)
  intro i x
  change evaluateMap (E:=D) (D:=D) i x (∑ k, (a k).descend ≫ (b k).descend) = D.sections i x
  rw [map_sum,← h i (D.sections i x)]
  apply Finset.sum_congr rfl
  intro k _
  change D.sections i (((a k).descend ≫ (b k).descend).app (domain C i) x) = _
  rw [Hom.comp_app,ConcreteCategory.comp_apply,(b k).on_sections,(a k).on_sections]

end IsoComm.V23.Detection
