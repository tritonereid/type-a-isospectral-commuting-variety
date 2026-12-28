import Proof.Small
import Proof.Extend
import Proof.Span
import Proof.Flag
import Proof.FirstTop

/-!
# Reduction to the positive-degree vanishing in the paper

In particular all extension statements are consequences of normality alone.
-/
namespace IsoComm

theorem main_iff_normal {n : ℕ} (hn : 0 < n) :
    Main n ↔ IsIntegrallyClosed (Coord n) := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  exact main_of_normal_regular hn h regular_of_normal

theorem main_of_vanishing {n : ℕ} (hn : 0 < n)
    (hv : ∀ m, Subsingleton (Top n m)) : Main n :=
  (main_iff_normal hn).mpr (normal_of_top (entry_spanning n) hv)

theorem theorem11_of_vanishing
    (hv : ∀ n, 2 < n → ∀ m, Subsingleton (Top n (m+1))) : Theorem11 := by
  intro n hn
  rcases le_or_gt n 2 with h|h
  · exact main_small hn h
  · apply main_of_vanishing hn
    rintro (_|m)
    · exact first_top n
    · exact hv n h m

end IsoComm
