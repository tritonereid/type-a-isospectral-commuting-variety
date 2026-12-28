import Proof.V23GeometricRealize
import Proof.V23GeometricPull

/-!
# Base change along maps given on charts

The descent of a family is the pullback of another descent whenever
the individual identifications with extension of scalars commute with
overlap maps. A compatible family of operators then commutes with the
resulting global isomorphism.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent.Cartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules TensorProduct Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {c d : ℕ} {B : Atlas d} {C : Atlas c}
    {E : Cartesian B} {D : Cartesian C}

lemma hom_ext_sections {M : B.scheme.Modules} [M.IsQuasicoherent]
    {f g : M ⟶ E.glue}
    (h : ∀ (i : Patch d) (x : Sec (chart B i) M),
       E.sections i (f.app (domain B i) x) = E.sections i (g.app (domain B i) x)) :
    f = g := by
  apply limit.hom_ext (F:=E.diagram)
  intro i
  apply direct_ext_on (chart B i)
  intro x
  rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
  exact congrArg _ ((E.sections i).injective (h i x))

structure Lift (p : B.scheme ⟶ C.scheme) (D : Cartesian C) (E : Cartesian B) where
  idx : Patch d → Patch c
  mono : Monotone idx
  alg : ∀ i, Algebra (C.B (idx i).val) (B.B i.val)
  square : ∀ i, letI := alg i
    chart B i ≫ p = affineMap (C.B (idx i).val) (B.B i.val) ≫ chart C (idx i)
  equiv : ∀ i, letI := alg i
    (B.B i.val ⊗[C.B (idx i).val] D.obj (idx i)) ≃ₗ[B.B i.val] E.obj i
  step : ∀ {i j : Patch d} (h : i ≤ j) (s : B.B i.val) (x : D.obj (idx i)),
    letI := alg i
    letI := alg j
    equiv j (B.step h s ⊗ₜ[C.B (idx j).val] D.step (mono h) x) =
      E.step h (equiv i (s ⊗ₜ[C.B (idx i).val] x))

namespace Lift
variable {p : B.scheme ⟶ C.scheme} (L : Lift p D E)

include L in
lemma qc : (P p D.glue).IsQuasicoherent := by
  apply qc_atlas (C:=B)
  intro S hS
  let i : Patch d := ⟨S,hS⟩
  let := L.alg i
  exact ⟨_,⟨pullTilde (L.square i) D.glue⟩⟩

def sections (i : Patch d) :
    letI := L.alg i
    (B.B i.val ⊗[C.B (L.idx i).val] D.obj (L.idx i)) ≃ₗ[B.B i.val]
      Sec (chart B i) (P p D.glue) := by
  letI := L.alg i
  exact (LinearEquiv.baseChange _ (B.B i.val) _ _ (D.sections (L.idx i)).symm).trans
    (pullEquiv (L.square i) D.glue)

lemma sections_step {i j : Patch d} (h : i ≤ j) (s : B.B i.val) (x : D.obj (L.idx i)) :
    letI := L.alg i
    letI := L.alg j
    along (P p D.glue) (chart_mono B h) (L.sections i (s ⊗ₜ[C.B (L.idx i).val] x)) =
      L.sections j (B.step h s ⊗ₜ[C.B (L.idx j).val] D.step (L.mono h) x) := by
  let := L.alg i
  let := L.alg j
  have := Diagram.openInclusion B h i.property
  have := Diagram.openInclusion C (L.mono h) (L.idx i).property
  have hx := D.sections_natural (L.mono h) ((D.sections (L.idx i)).symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  dsimp only [sections,LinearEquiv.trans_apply]
  rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,← hx,
    LinearEquiv.symm_apply_apply]
  have e := pullEquiv_natural (L.square i) D.glue (L.square j)
    (g:=CommRingCat.ofHom (C.step (L.mono h))) (j:=CommRingCat.ofHom (B.step h))
    (C.chart_comp (L.mono h) (L.idx i).property (L.idx j).property)
    (B.chart_comp h i.property j.property) s ((D.sections (L.idx i)).symm x)
  rw [openStep_apply] at e
  exact e

def realize : Realization E (P p D.glue) where
  read i := (L.sections i).symm.trans (L.equiv i)
  natural := by
    intro i j h x
    let := L.alg i
    let := L.alg j
    obtain ⟨x,rfl⟩ := (L.sections i).surjective x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
    | tmul s x =>
      rw [L.sections_step,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,L.step]

def iso : P p D.glue ≅ E.glue := by
  have := L.qc
  exact L.realize.iso

lemma iso_value (i : Patch d) (x : Sec (chart B i) (P p D.glue)) :
    E.sections i (L.iso.hom.app (domain B i) x) = L.equiv i ((L.sections i).symm x) := by
  have := L.qc
  exact L.realize.iso_value i x

lemma sections_map (f : Morphism D D) (i : Patch d) (s : B.B i.val) (x : D.obj (L.idx i)) :
    letI := L.alg i
    sectionsMap ((Scheme.Modules.pullback p).map f.descend) (chart B i)
      (L.sections i (s ⊗ₜ[C.B (L.idx i).val] x)) =
      L.sections i (s ⊗ₜ[C.B (L.idx i).val] f.app (L.idx i) x) := by
  let := L.alg i
  have hx := f.on_sections (L.idx i) ((D.sections (L.idx i)).symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  dsimp only [sections,LinearEquiv.trans_apply]
  rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,pullEquiv_map,← hx,
    LinearEquiv.symm_apply_apply]
  rfl

theorem intertwine (f : Morphism D D) (g : Morphism E E)
    (hf : ∀ (i : Patch d) (s : B.B i.val) (x : D.obj (L.idx i)),
      letI := L.alg i
      L.equiv i (s ⊗ₜ[C.B (L.idx i).val] f.app (L.idx i) x) =
        g.app i (L.equiv i (s ⊗ₜ[C.B (L.idx i).val] x))) :
    (Scheme.Modules.pullback p).map f.descend ≫ L.iso.hom = L.iso.hom ≫ g.descend := by
  have := L.qc
  apply hom_ext_sections
  intro i x
  let := L.alg i
  obtain ⟨x,rfl⟩ := (L.sections i).surjective x
  rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
    L.iso_value,g.on_sections,L.iso_value]
  change L.equiv i ((L.sections i).symm (sectionsMap
    ((Scheme.Modules.pullback p).map f.descend) (chart B i) (L.sections i x))) = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [L.sections_map,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,hf]

end Lift
end IsoComm.V19.Hilb.Affine.Descent.Cartesian
