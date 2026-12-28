import Proof.RankThree
import Proof.Transverse

/-! Verification up to rank three and the remaining ranks. -/

namespace IsoComm

theorem through_three {n : ℕ} (hn : 0 < n) (hs : n ≤ 3) : Main n := by
  rcases eq_or_lt_of_le hs with rfl|hlt
  · exact main_three
  exact main_small hn (by omega)

theorem theorem11_iff_above_three : Theorem11 ↔ ∀ n, 3 < n → DistinctTransverse n := by
  refine ⟨fun h n hn => theorem11_iff_transverse.mp h n (by omega), ?_⟩
  intro h n hn
  rcases le_or_gt n 3 with hs|hs
  · exact through_three hn hs
  · exact (main_iff_transverse hn).mpr (h n hs)

end IsoComm
