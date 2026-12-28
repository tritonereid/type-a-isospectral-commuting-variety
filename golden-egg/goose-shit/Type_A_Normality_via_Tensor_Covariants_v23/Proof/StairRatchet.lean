import Proof.StairChoices

/-!
# Exceptional layers for three columns

When the edge from zero to two is bad, multiply by the difference of
the fixed and moving first coordinates. Otherwise, if only the edge
from one to two is bad, the moving first coordinate alone suffices.
-/
noncomputable section
namespace IsoComm.Chart.Stair.Three
open MvPolynomial

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
    {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {V : Finset (Fin d)}
    (h : Ratchet x c e k V)
include h

lemma Ratchet.special_zero (hx : x 0 = 0) {l : Fin d} (hl : l ∈ V)
    (hb : bad x c e l 0 2) : Realize d (x,c) := by
  refine realize_family (x,c) (fun σ => choice x c e k V σ 1 -
    choice x c e k V σ (σ l 0)) _ (guard_dvd _ _ _ _ _ h) ?_ ?_
  · rw [Finset.sum_sub_distrib]
    exact (generated_fixed ..).sub (generated_moving _ _ _ _ _ l 0)
  intro σ
  by_cases ha : allowed (guard x c e k V) (color e σ)
  · have hn := h.exclude_two ha hl (by decide) hb
    rcases show σ l 0 = 0 ∨ σ l 0 = 1 by omega with hz|ho
    · rw [hz]
      have hg := h.one_piece hx σ (fun ha => h.secure_of_zero ha hl hz)
      simpa only [sub_zero] using hg.sub (h.zero_piece σ)
    · have he : σ ≠ 1 := by
        rintro rfl
        exact (show (0:Fin 3) ≠ 1 by decide) ho
      rw [ho,sub_self,ite_eq_right he]
      exact Piece.zero _ _
  have he : σ ≠ 1 := fun hh => ha (hh ▸ h.identity_allowed)
  rw [choice_vanish _ _ _ _ _ ha,choice_vanish _ _ _ _ _ ha,sub_self,ite_eq_right he]
  exact Piece.zero _ _

lemma Ratchet.special_one (hx : x 0 = 0) {l : Fin d} (hl : l ∈ V)
    (hn : ¬ bad x c e l 0 2) (hb : bad x c e l 1 2) : Realize d (x,c) := by
  refine realize_family (x,c) (fun σ => choice x c e k V σ (σ l 1))
    _ (guard_dvd _ _ _ _ _ h) (generated_moving _ _ _ _ _ l 1) ?_
  intro σ
  by_cases ha : allowed (guard x c e k V) (color e σ)
  · have ht := h.exclude_two ha hl (by decide) hb
    rcases show σ l 1 = 0 ∨ σ l 1 = 1 by omega with hz|ho
    · have he : σ ≠ 1 := by
        rintro rfl
        exact (show (1:Fin 3) ≠ 0 by decide) hz
      rw [hz,ite_eq_right he]
      exact h.zero_piece σ
    rw [ho]
    exact h.one_piece hx σ (fun _ => h.secure_of_one hl hn ho)
  have he : σ ≠ 1 := fun hh => ha (hh ▸ h.identity_allowed)
  rw [choice_vanish _ _ _ _ _ ha,ite_eq_right he]
  exact Piece.zero _ _

theorem Ratchet.realize (hx : x 0 = 0) : Realize d (x,c) := by
  by_cases h0 : ∃ l ∈ V, bad x c e l 0 2
  · obtain ⟨l,hl,hb⟩ := h0
    exact h.special_zero hx hl hb
  push Not at h0
  by_cases h1 : ∃ l ∈ V, bad x c e l 1 2
  · obtain ⟨l,hl,hb⟩ := h1
    exact h.special_one hx hl (h0 l hl) hb
  push Not at h1
  exact h.no_special hx (fun l hl => ⟨h0 l hl,h1 l hl⟩)

end IsoComm.Chart.Stair.Three
