import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Right orthogonality along a finite resolution

The argument is stated for any property satisfying the implication
from the first two terms to the third term of a short exact sequence.
No global choice of resolutions is required.
-/
noncomputable section
namespace IsoComm.V23.Detection
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 500000

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem next_short {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (w : f ≫ g = 0) (he : (ShortComplex.mk f g w).Exact) :
    ∃ h : cokernel.desc f g w ≫ cokernel.π g = 0,
      (ShortComplex.mk (cokernel.desc f g w) (cokernel.π g) h).ShortExact := by
  have h : cokernel.desc f g w ≫ cokernel.π g = 0 := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [← Category.assoc,cokernel.π_desc,cokernel.condition,comp_zero]
  let S := ShortComplex.mk (cokernel.desc f g w) (cokernel.π g) h
  let a : ShortComplex.cokernelSequence g ⟶ S :=
    ShortComplex.homMk (cokernel.π f) (𝟙 Z) (𝟙 (cokernel g))
      (by change cokernel.π f ≫ cokernel.desc f g w = g ≫ 𝟙 Z
          rw [cokernel.π_desc,Category.comp_id])
      (by change 𝟙 Z ≫ cokernel.π g = cokernel.π g ≫ 𝟙 _
          rw [Category.id_comp,Category.comp_id])
  have : Epi a.τ₁ := inferInstanceAs (Epi (cokernel.π f))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 Z))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel g)))
  exact ⟨h, ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp
    (ShortComplex.cokernelSequence_exact g)) he.mono_cokernelDesc
    (inferInstanceAs (Epi (cokernel.π g)))⟩

theorem of_finite_resolution (P : C → Prop)
    (step : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (W : ℕ → C) (d : ∀ q : ℕ, W (q+1) ⟶ W q)
    (hd : ∀ q, d (q+1) ≫ d q = 0)
    (he : ∀ q, (ShortComplex.mk (d (q+1)) (d q) (hd q)).Exact)
    (hp : ∀ q, P (W q)) (n : ℕ) (hn : IsZero (W (n+1))) :
    P (cokernel (d 0)) := by
  suffices ∀ k q : ℕ, k + q = n → P (cokernel (d q)) from this n 0 (Nat.add_zero _)
  intro k
  induction k with
  | zero =>
    intro q hq
    rw [zero_add] at hq
    subst q
    have hm : Mono (d n) := ⟨fun _ _ _ => hn.eq_of_tgt _ _⟩
    exact step (ShortComplex.cokernelSequence (d n))
      (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (d n)) hm (inferInstanceAs (Epi (cokernel.π (d n)))))
      (hp (n+1)) (hp n)
  | succ k ih =>
    intro q hq
    obtain ⟨_,hs⟩ := next_short (d (q+1)) (d q) (hd q) (he q)
    exact step _ hs (ih (q+1) (by omega)) (hp q)

end IsoComm.V23.Detection

