import Proof.StairThreeLow
import Proof.StairThreeHigh
import Proof.StairHard

/-!
# Triangular representatives for all three-column paths

Use the last layer whose low step sees column one at a height one unit
above its own. If there is such a layer, the order of its low and middle
steps determines which column to rotate. The resulting three-column
representatives also give pairwise sharpness in arbitrary rank.
-/

namespace IsoComm.Chart.Stair.Three

theorem exists_ratchet {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
    (hd : 0 < d) (hx : x 0 = 0) (hb : x 2 < x 1) (hc : ∀ i, degree c i = d) :
    ∃ (e : Fin d × Fin 3 ≃ Fin m) (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)),
      Ratchet x c e k V := by
  classical
  obtain ⟨e,k,G⟩ := exists_grid hd hx hb hc
  by_cases hs : ∃ l, trouble x c e l
  · let S := Finset.univ.filter (trouble x c e)
    obtain ⟨l,hl⟩ := hs
    have hn : S.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
    let r := S.max' hn
    have hr : trouble x c e r := (Finset.mem_filter.mp (S.max'_mem hn)).2
    have hmax (v : Fin d) (h : r < v) : ¬trouble x c e v := fun hv =>
      h.not_ge (S.le_max' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
    have ha : e (r,0) ≠ e (r,2) :=
      fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd (e.injective h))
    rcases ha.lt_or_gt with ht|ht
    · obtain ⟨f,V,hf⟩ := G.low_rotation hr hmax ht
      exact ⟨f,k,V,hf⟩
    obtain ⟨f,V,hf⟩ := G.high_rotation hr hmax ht
    exact ⟨f,k,V,hf⟩
  exact ⟨e,k,∅,G.no_trouble (not_exists.mp hs)⟩

end IsoComm.Chart.Stair.Three

namespace IsoComm.Chart.Stair.ModulePath

theorem three_cases : ThreeCases := three_cases_of_ratchet Three.exists_ratchet

theorem all_sharp {n m d : ℕ} {a : Idx n m} (ha : Balanced d a) : Sharp d a :=
  sharp_of_three three_cases ha

end IsoComm.Chart.Stair.ModulePath
