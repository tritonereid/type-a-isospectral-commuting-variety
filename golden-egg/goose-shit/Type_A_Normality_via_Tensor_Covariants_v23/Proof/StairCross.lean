import Proof.StairAffine

/-!
# Crossings at the cut of the rotating path
-/

namespace IsoComm.Chart.Stair.Affine

open Separator
variable {n m d : ℕ}

def down (x : Fin n → ℕ) (c : Fin m → Fin n) (i j : Fin n) (t : ℕ) :=
  before (fun k : Fin m => c k = j ∧ Ht x c k.val j + 1 = Ht x c k.val i) t

lemma cross_balance (x : Fin n → ℕ) (c : Fin m → Fin n) {i j : Fin n} (hij : i ≠ j)
    (t : ℕ) (ht : t ≤ m) :
    (crossings x c i j t).card + (if x j < x i then 1 else 0) =
    (down x c i j t).card + (if Ht x c t j < Ht x c t i then 1 else 0) := by
  induction t with
  | zero => simp [crossings,down,before]
  | succ t ih =>
    have htm : t < m := ht
    let s : Fin m := ⟨t,htm⟩
    have h := ih htm.le
    change (crossings x c i j (s.val+1)).card + (if x j < x i then 1 else 0) =
      (down x c i j (s.val+1)).card +
        (if Ht x c (s.val+1) j < Ht x c (s.val+1) i then 1 else 0)
    change (crossings x c i j s.val).card + (if x j < x i then 1 else 0) =
      (down x c i j s.val).card + (if Ht x c s.val j < Ht x c s.val i then 1 else 0) at h
    rw [crossings,down,before_succ,before_succ,Ht_succ,Ht_succ]
    unfold crossings down at h
    by_cases he : c s = i
    · simp only [he,hij,↓reduceIte,true_and,false_and]
      split_ifs at h ⊢ <;> omega
    by_cases hf : c s = j
    · simp only [hf,hij.symm,↓reduceIte,true_and,false_and]
      split_ifs at h ⊢ <;> omega
    simp only [he,hf,↓reduceIte,false_and,Nat.add_zero]
    exact h

lemma reverse_cost (x : Fin n → ℕ) {c : Fin m → Fin n} (h : ∀ i, degree c i = d)
    {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun k : Fin m =>
      c k = j ∧ Ht x c k.val j + 1 = Ht x c k.val i).card = cost x c i j := by
  have e := cross_balance x c hij m le_rfl
  simpa [crossings,down,before,h,cost] using e.symm

lemma steps_cycle_iff (c : Fin m → Fin (n+1)) (i : Fin (n+1)) (t : Fin m) :
    steps c t = cycle n i ↔ c t = i := (cycle n).injective.eq_iff

lemma cost_succ (x : Fin (n+1) → ℕ) (c : Fin m → Fin (n+1)) (i j : Fin n) :
    cost (levels x) (steps c) i.succ j.succ = cost x c i.castSucc j.castSucc := by
  rw [← cycle_cast,← cycle_cast]
  simp only [cost,steps_cycle_iff,Ht_cycle,Fin.castSucc_ne_last,↓reduceIte,Nat.add_zero]

lemma cost_zero (x : Fin (n+1) → ℕ) {c : Fin m → Fin (n+1)} (h : ∀ i, degree c i = d)
    (i : Fin n) :
    cost (levels x) (steps c) 0 i.succ = cost x c i.castSucc (Fin.last n) := by
  rw [← cycle_last n,← cycle_cast]
  rw [cost]
  simp only [steps_cycle_iff,Ht_cycle,Fin.castSucc_ne_last,↓reduceIte,Nat.add_zero]
  exact reverse_cost x h (Fin.castSucc_ne_last i)

end IsoComm.Chart.Stair.Affine
