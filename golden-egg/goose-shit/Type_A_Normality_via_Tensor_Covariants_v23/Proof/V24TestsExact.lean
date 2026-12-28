import Proof.V23DetectionDescend

/-! # Short exactness of descended diagrams detected on affine intersections -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Cartesian Scheme.Modules Detection
variable {d : ℕ} {C : Atlas d} {D E F : Cartesian C}

def zeros (D : Cartesian C) : Morphism D D where
  app _ := 0
  natural h _ := (map_zero (D.step h)).symm

lemma descend_zeros (D : Cartesian C) : (zeros D).descend = 0 := by
  apply hom_ext_sections (E:=D)
  intro i x
  rw [(zeros D).on_sections]
  exact (map_zero (D.sections i)).symm

theorem injective_on_charts (f : Morphism D E) (h : ∀ i, Function.Injective (f.app i)) :
    Mono f.descend := by
  have he : ∀ i, Function.Exact ((zeros D).app i) (f.app i) := by
    intro i x
    constructor
    · intro hx
      exact ⟨0,h i (by rw [hx]; exact map_zero _)⟩
    · rintro ⟨y,rfl⟩
      exact map_zero _
  exact ((ShortComplex.mk _ _ (descend_zero _ _ he)).exact_iff_mono
    (descend_zeros D)).mp (descend_exact _ _ he)

theorem surjective_on_charts (f : Morphism D E) (h : ∀ i, Function.Surjective (f.app i)) :
    Epi f.descend := by
  have he : ∀ i, Function.Exact (f.app i) ((zeros E).app i) :=
    fun i x => ⟨fun _ => h i x,fun _ => rfl⟩
  exact ((ShortComplex.mk _ _ (descend_zero _ _ he)).exact_iff_epi
    (descend_zeros E)).mp (descend_exact _ _ he)

def sequence (f : Morphism D E) (g : Morphism E F) (e : ∀ i, Function.Exact (f.app i) (g.app i)) :=
  ShortComplex.mk f.descend g.descend (descend_zero f g e)

theorem on_charts (f : Morphism D E) (g : Morphism E F) (e : ∀ i, Function.Exact (f.app i) (g.app i))
    (a : ∀ i, Function.Injective (f.app i)) (b : ∀ i, Function.Surjective (g.app i)) :
    (sequence f g e).ShortExact :=
  ShortComplex.ShortExact.mk' (descend_exact f g e)
    (injective_on_charts f a) (surjective_on_charts g b)

end IsoComm.V23.Tests
