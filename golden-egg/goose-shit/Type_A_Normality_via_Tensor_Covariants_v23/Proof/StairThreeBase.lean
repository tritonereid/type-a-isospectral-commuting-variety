import Proof.StairThreeMixed

/-!
# The ordinary comparisons and the exceptional set

The first and second columns may need an extra comparison when the
second column has just one more unit. The final such comparison chooses
the point where a cyclic change of the layers takes place.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {i j : Fin 3} {l : Fin d}

variable {f : Fin d × Fin 3 ≃ Fin m} {V : Finset (Fin d)}

def trouble (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (l : Fin d) : Prop :=
  ctr x l < d ∧ x 1 ≤ ctr x l + 1 ∧ Ht x c (e (l,0)).val 1 = ctr x l + 1

abbrev Cap (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)) (i j : Fin 3) :=
  (Finset.univ.filter fun l => badAt x c e k V l i j).card ≤ cost x c i j

lemma ctr_lt {u v : Fin d} (hu : u < v) : ctr x u < ctr x v :=
  Nat.add_lt_add_left hu _

lemma height_le (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (i : Fin 3)
    {u v : Fin m} (h : u ≤ v) : Ht x c u.val i ≤ Ht x c v.val i :=
  Ht_mono_time x c i h

lemma height_time (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (i : Fin 3)
    {u v : Fin m} (h : Ht x c u.val i < Ht x c v.val i) : u < v :=
  lt_of_not_ge (fun hn => h.not_ge (height_le x c i hn))

lemma Grid.earlier (G : Grid x c e k) {u v : Fin d} (hu : u < v) :
    e (u,2) < e (v,2) :=
  height_time x c 2 (by rw [G.middle,G.middle]; exact ctr_lt hu)

lemma Grid.normal01 (G : Grid x c e k) (h : ¬ trouble x c e l)
    (he : edge k V l 0 1) (hu : f (l,0) = e (l,0)) (hv : f (l,1) = e (l,1))
    (hb : bad x c f l 0 1) : Ht x c (f (l,0)).val 0 = Ht x c (f (l,0)).val 1 := by
  obtain ⟨ha,hd⟩ := (G.eq01 l).mp he.1
  have hh := G.low l ha
  have hj := G.high l hd
  have he' : Ht x c (e (l,0)).val 1 ≠ ctr x l + 1 := fun eq => h ⟨ha,hd,eq⟩
  unfold bad risk at hb
  rw [hu,hv] at hb
  rw [hu]
  rcases hb with ⟨ht,hl⟩|⟨ht,hl⟩
  · have hm := height_le x c 1 ht.le
    rw [Stair.ht,Stair.ht,encoded_lt] at hl
    omega
  · have hm := height_le x c 0 ht.le
    rw [Stair.ht,Stair.ht,encoded_lt] at hl
    omega

lemma Grid.normal02 (G : Grid x c e k) (hf : ∀ l i, c (f (l,i)) = i)
    (h0 : ∀ l, f (l,0) = e (l,0)) (h2 : ∀ l, f (l,2) = e (l,2)) :
    Cap x c f k V 0 2 := by
  apply count_forward hf
  intro l hl
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
  refine (forward (by decide : (0 : Fin 3) < 2) ?_ hb).2
  rw [h0,h2,G.middle,G.low l ((G.eq02 l).mp ha.1)]

lemma Grid.normal12 (G : Grid x c e k) (hf : ∀ l i, c (f (l,i)) = i)
    (h1 : ∀ l, f (l,1) = e (l,1)) (h2 : ∀ l, f (l,2) = e (l,2)) :
    Cap x c f k V 1 2 := by
  apply count_backward (by decide : (1 : Fin 3) ≠ 2) hf G.deg
  intro l hl
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
  refine (backward (by decide : (1 : Fin 3) < 2) ?_ hb).2
  rw [h1,h2,G.middle,G.high l ((G.eq12 l).mp ha.1)]


lemma Grid.finish (G : Grid x c e k) (hf : ∀ l i, c (f (l,i)) = i) (hs : V.card ≤ 1)
    (hv : ∀ r ∈ V, ctr x r < d ∧ x 1 ≤ ctr x r + 1)
    (hb : ∀ r ∈ V, bad x c f r 0 2 ∨ bad x c f r 1 2)
    (hc : Cap x c f k V 0 1) (hd : Cap x c f k V 0 2) (he : Cap x c f k V 1 2) :
    Ratchet x c f k V := by
  refine ⟨hf,G.zero,G.le,G.sum_one,G.sum_two,hs,?_,fun r hr _ => hb r hr,?_⟩
  · intro r hr i
    have h1 := (G.eq01 r).mpr (hv r hr)
    have h2 := (G.eq02 r).mpr (hv r hr).1
    fin_cases i
    · exact G.zero r
    · exact h1.symm.trans (G.zero r)
    · exact h2.symm.trans (G.zero r)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | exact hc | exact hd | exact he

lemma Grid.no_trouble (G : Grid x c e k) (h : ∀ l, ¬trouble x c e l) :
    Ratchet x c e k ∅ := by
  refine G.finish G.steps (by simp) (by simp) (by simp) ?_
    (G.normal02 G.steps (fun _ => rfl) (fun _ => rfl))
    (G.normal12 G.steps (fun _ => rfl) (fun _ => rfl))
  apply count_forward G.steps
  intro l hl
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
  exact G.normal01 (h l) ha rfl rfl hb

lemma off_pivot {r : Fin d} (h : edge k {r} l 0 1) : l ≠ r := by
  simpa using h.2

end IsoComm.Chart.Stair.Three
