import Proof.WalkCount

/-!
# Cutting the binary path at its last return

After the last crossing, fix all remaining steps in one of the two
columns. The opposite steps are then determined by the degree condition.
The resulting saving pays for all allowed smaller starting exponents.
-/

namespace IsoComm.Chart.Stair.Separator
variable {n r d : ℕ} {x : Fin n → ℕ} {c : Fin r → Fin n} {i j : Fin n}

structure Cut (x : Fin n → ℕ) (c : Fin r → Fin n) (i j : Fin n) (t : ℕ) : Prop where
  bound : t ≤ r
  levels : (x j < x i ∧ Ht x c t i = Ht x c t j + 1) ∨
           (x i ≤ x j ∧ Ht x c t i = Ht x c t j)
  early : ∀ k : Fin r, c k = i → Ht x c k.val i = Ht x c k.val j → k.val < t

lemma cross_next (hij : i < j) {k : Fin r} (hki : c k = i)
    (hk : Ht x c k.val i = Ht x c k.val j) :
    Ht x c (k.val+1) i = Ht x c (k.val+1) j + 1 := by
  rw [Ht_succ,Ht_succ]
  simp [hki,hk,hij.ne]

theorem exists_cut (hij : i < j) (hi : degree c i = d) (hj : degree c j = d)
    (hc : 0 < cost x c i j) : ∃ t, Cut x c i j t := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hc
  obtain ⟨hui,hue⟩ := (Finset.mem_filter.mp hu).2
  have hun := cross_next hij hui hue
  rcases lt_or_ge (x j) (x i) with h|h
  · let p := fun t => Ht x c t i ≤ Ht x c t j
    let S := (Finset.range (r+1)).filter p
    have hS : S.Nonempty := ⟨u.val,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hue.le⟩⟩
    obtain ⟨s,hs,hmax⟩ := S.exists_max_image id hS
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hs
    have hsr : s < r := by
      have := Finset.mem_range.mp hb
      have hsne : s ≠ r := by
        rintro rfl
        simp [p,hi,hj] at he
        omega
      omega
    have hn : Ht x c (s+1) j < Ht x c (s+1) i := by
      by_contra! hh
      have hh' : s+1 ≤ s := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
      omega
    refine ⟨s+1,hsr,.inl ⟨h,?_⟩,?_⟩
    · have hi' := Ht_succ x c ⟨s,hsr⟩ i
      have hj' := Ht_succ x c ⟨s,hsr⟩ j
      simp only at hi' hj'
      dsimp [p] at he
      split_ifs at hi' hj' <;> omega
    intro k _ hk
    exact Nat.lt_succ_of_le (hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hk.le⟩))
  · let p := fun t => Ht x c t j < Ht x c t i
    let S := (Finset.range (r+1)).filter p
    have hS : S.Nonempty := ⟨u.val+1,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by dsimp [p];omega⟩⟩
    obtain ⟨s,hs,hmax⟩ := S.exists_max_image id hS
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hs
    have hsr : s < r := by
      have := Finset.mem_range.mp hb
      have hsne : s ≠ r := by
        rintro rfl
        simp [p,hi,hj] at he
        omega
      omega
    have hn : Ht x c (s+1) i ≤ Ht x c (s+1) j := by
      by_contra! hh
      have hh' : s+1 ≤ s := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
      omega
    refine ⟨s+1,hsr,.inr ⟨h,?_⟩,?_⟩
    · have hi' := Ht_succ x c ⟨s,hsr⟩ i
      have hj' := Ht_succ x c ⟨s,hsr⟩ j
      simp only at hi' hj'
      dsimp [p] at he
      split_ifs at hi' hj' <;> omega
    intro k he hk
    have hkn := cross_next hij he hk
    have hks : k.val+1 ≤ s := hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by dsimp [p];omega⟩)
    omega

def starts (x : Fin n → ℕ) (i j : Fin n) :=
  if x j < x i then Finset.Ioo (x j) (x i) else Finset.Ioc (x i) (x j)

def lesser (x : Fin n → ℕ) (i j : Fin n) := if x j < x i then j else i

def marks (x : Fin n → ℕ) (c : Fin r → Fin n) (i j : Fin n) (t : ℕ) :=
  before (marked x c i j) t ∪ suffix c t (lesser x i j)

lemma marks_mem {t : ℕ} {k : Fin r} (hk : k ∈ marks x c i j t) :
    c k = i ∨ c k = j := by
  rcases Finset.mem_union.mp hk with hb|hs
  · rcases (Finset.mem_filter.mp hb).2.2 with ⟨he,_⟩|⟨he,_⟩
    · exact .inl he
    · exact .inr he
  have he := (Finset.mem_filter.mp hs).2.2
  unfold lesser at he
  split_ifs at he <;> tauto

theorem Cut.count (hij : i < j) (hi : degree c i = d) (hj : degree c j = d)
    {t : ℕ} (ht : Cut x c i j t) :
    (starts x i j).card + (marks x c i j t).card + cost x c i j ≤ d := by
  have h := count_before x c hij t ht.bound
  have hc : (crossings x c i j t).card = cost x c i j := by
    unfold cost
    congr 1
    ext k
    simp only [crossings,before,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_right_of_imp fun he => ht.early k he.1 he.2
  rw [hc] at h
  have hdis : Disjoint (before (marked x c i j) t) (suffix c t (lesser x i j)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact not_le_of_gt (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  rw [marks,Finset.card_union_of_disjoint hdis]
  rcases ht.levels with ⟨hs,he⟩|⟨hs,he⟩
  · have hf := count_suffix x c j t
    rw [starts,lesser,ite_eq_left hs,ite_eq_left hs,Nat.card_Ioo]
    omega
  · have hf := count_suffix x c i t
    rw [starts,lesser,ite_eq_right (not_lt.mpr hs),ite_eq_right (not_lt.mpr hs),Nat.card_Ioc]
    omega

end IsoComm.Chart.Stair.Separator
