import Proof.PinGraph
import Proof.RankThree

/-!
# The degree-one corank reduction

In degree one, the last two row counts follow from interpolation with
two fewer rows. The remaining case is proved with the alternating form
on the rows and interpolation on the reduced union of one-output graphs.
-/

noncomputable section
namespace IsoComm.Chart
open FischerRows Pinned

theorem Interpolation.corank {n : ℕ} (hi : Interpolation (n+2) n 1) :
    Interpolation (n+2) (n+1) 1 := by
  intro P hw hp
  by_contra hn
  obtain ⟨Q,h⟩ := highest_exists (residual_exists hw hp hn)
  obtain ⟨c,hc⟩ := h.degrees hi
  have hQ : Shape Q c := ⟨h.toResidual,hi,fun i => by simpa [c.succAbove_ne] using hc (c.succAbove i)⟩
  exact h.toResidual.not_generated h.ne hQ.generated

theorem interpolation_one_iff_corank {n : ℕ} :
    (∀ r, Interpolation (n+2) r 1) ↔ Interpolation (n+2) n 1 := by
  refine ⟨fun h => h _,fun h => ?_⟩
  exact (h.corank.succ_row (interpolation_zero _ _)).rows

theorem theorem11_of_rectangular_interpolation
    (h₁ : ∀ n, 1 < n → Interpolation (n+2) n 1)
    (h₂ : ∀ n, 2 < n → ∀ d, Interpolation (n+1) n (d+2))
    : Theorem11 := by
  apply theorem11_of_pred_rows_interpolation
  intro n hn d
  rcases lt_or_eq_of_le (show 2 ≤ n from hn) with h|rfl
  · cases d with
    | zero =>
      cases n with
      | zero => omega
      | succ n => exact (h₁ n (by omega)).corank
    | succ d => exact h₂ n h d
  · exact (interpolation_three (d+1)).rows 2

end IsoComm.Chart
