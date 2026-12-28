import Proof.V24TestsComponent
import Proof.V24TestsRecover
import Proof.V24FixedBundle

/-! # The geometric evaluation maps are the components of the short exact sequence -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Procesi
variable {n m : ℕ} {S T W : Finset (Fin (count n m))}

open Cartesian Geometric Scheme.Modules
variable (E : Cartesian (bAtlas n m))

def takeOut (t : Gen n m) : Morphism ((copies n m).tensor E) E where
  app i := get i.val (E.obj i) t
  natural := fun {i j} h => get_natural (show i.val ⊆ j.val from h) (E.step h) t

def putIn (t : Gen n m) : Morphism E ((copies n m).tensor E) where
  app i := put i.val (E.obj i) t
  natural := fun {i j} h => put_natural (show i.val ⊆ j.val from h) (E.step h) t

theorem total :
    ∑ t, (takeOut E t).descend ≫ (putIn E t).descend = 𝟙 ((copies n m).tensor E).glue :=
  Detection.descend_sum _ _ fun i => assemble_all i.val (E.obj i)

theorem component (t : Gen n m) :
    ((allEvaluations n m).tensorRight E).descend ≫ (takeOut E t).descend =
      ((dualPolynomial (generator n m t)).tensorRight E).descend ≫ (Fixed.evaluateOne E).descend := by
  apply hom_ext_sections (E:=E)
  intro i x
  rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
    Morphism.on_sections,Morphism.on_sections,Morphism.on_sections,Morphism.on_sections]
  exact test_action i.val (E.obj i) t _

abbrev out (t : Gen n m) : (orderedRow E).X₂ ⟶ orderedSheaf E := onOrdered (takeOut E t)
abbrev back (t : Gen n m) : orderedSheaf E ⟶ (orderedRow E).X₂ := onOrdered (putIn E t)

theorem ordered_total : ∑ t, out E t ≫ back E t = 𝟙 (orderedRow E).X₂ := by
  have h := congrArg (Scheme.Modules.pullback (pr₁ n m)).map (total E)
  rw [Functor.map_sum,CategoryTheory.Functor.map_id] at h
  simp only [Functor.map_comp] at h
  exact h

abbrev evOne (n m : ℕ) : Geometric.five n m ⟶ Geometric.six n m :=
  onOrdered (Fixed.evaluateOne (baseSix n m))

abbrev ev (p : R n m) : Geometric.five n m ⟶ Geometric.six n m :=
  Geometric.poly p ≫ evOne n m

theorem eval_formula (t : Gen n m) :
    (orderedRow (baseSix n m)).f ≫ out (baseSix n m) t = ev (generator n m t) := by
  have h := congrArg (Scheme.Modules.pullback (pr₁ n m)).map (component (baseSix n m) t)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

theorem evOne_fixed (n m : ℕ) :
    evOne n m = (Fixed.beforePush n m).proj := (Fixed.beforePush_proj n m).symm

end IsoComm.V23.Tests
