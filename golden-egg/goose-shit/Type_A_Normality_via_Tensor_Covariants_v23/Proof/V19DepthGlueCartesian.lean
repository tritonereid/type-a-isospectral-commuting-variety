import Proof.V19DepthGluePush
import Proof.V19DepthOpenIso

/-! # Cartesian families of modules on the determinant charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open TensorProduct Glued

variable {a : Spec R ⟶ X} {b : Spec S ⟶ X} {f : R ⟶ S}
    {V : ModuleCat R} {W : ModuleCat S} {u : V →ₛₗ[f.hom] W}
    (e : Spec.map f ≫ a = b) (hu : Extends f u)
    [IsOpenImmersion a] [IsOpenImmersion (Spec.map f)]

lemma lifted_iso (U : X.Opens) (hU : (U : Set X) ∩ Set.range a ⊆ Set.range b) :
    IsIso ((lifted e hu).app U) := by
  rw [lifted,Hom.comp_app,pushforward_map_app]
  have he : a ⁻¹ᵁ U ≤ (Spec.map f).opensRange := by
    intro y hy
    obtain ⟨z,hz⟩ := hU (show a y ∈ _ from ⟨hy,Set.mem_range_self _⟩)
    refine ⟨z,a.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,e,hz]
  have := local_iso hu _ he
  infer_instance

/-- The data of modules on affine chart intersections, with the actual
restriction maps exhibiting extension of scalars. -/
structure Cartesian {d : ℕ} (C : Atlas d) where
  obj : ∀ i : Patch d, ModuleCat.{0} (C.B i.val)
  step : ∀ {i j : Patch d} (h : i ≤ j), obj i →ₛₗ[C.step h] obj j
  refl : ∀ i (x : obj i), step (le_refl i) x = x
  trans : ∀ {i j k : Patch d} (h : i ≤ j) (l : j ≤ k) (x : obj i),
    step l (step h x) = step (h.trans l) x
  change : ∀ {i j : Patch d} (h : i ≤ j),
    Extends (CommRingCat.ofHom (C.step h)) (step h)

namespace Cartesian
variable {d : ℕ} {C : Atlas d} (D : Cartesian C) {i j k : Patch d}

abbrev chart (C : Atlas d) (i : Patch d) := C.chartMap i.val i.property
abbrev block (i : Patch d) := direct (chart C i) (D.obj i)

def arrow (h : i ≤ j) : D.block i ⟶ D.block j := by
  have := Diagram.openInclusion C h i.property
  exact lifted (C.chart_comp h i.property j.property) (D.change h)

end Cartesian
end IsoComm.V19.Hilb.Affine.Descent
