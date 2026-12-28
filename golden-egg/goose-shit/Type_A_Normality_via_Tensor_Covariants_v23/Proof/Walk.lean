import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Paths of the polarized exponents

At step t, the column c t receives a new unit. For i < j a crossing
is a step in column i when its current level equals that of j.
-/

namespace IsoComm.Chart.Stair
variable {n r : ℕ}

def degree (c : Fin r → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t => c t = i).card

def Ht (x : Fin n → ℕ) (c : Fin r → Fin n) (t : ℕ) (i : Fin n) : ℕ :=
  x i + (Finset.univ.filter fun k : Fin r => k.val < t ∧ c k = i).card

def cost (x : Fin n → ℕ) (c : Fin r → Fin n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin r => c k = i ∧ Ht x c k.val i = Ht x c k.val j).card

def initial (x : Fin n → ℕ) (i j : Fin n) : ℕ :=
  max (n*x i+i.val) (n*x j+j.val)

@[simp] lemma Ht_zero (x : Fin n → ℕ) (c : Fin r → Fin n) (i : Fin n) :
    Ht x c 0 i = x i := by simp [Ht]

@[simp] lemma Ht_end (x : Fin n → ℕ) (c : Fin r → Fin n) (i : Fin n) :
    Ht x c r i = x i + degree c i := by simp [Ht,degree]

lemma Ht_succ (x : Fin n → ℕ) (c : Fin r → Fin n) (t : Fin r) (i : Fin n) :
    Ht x c (t.val+1) i = Ht x c t.val i + if c t = i then 1 else 0 := by
  let s (k : ℕ) := Finset.univ.filter fun a : Fin r => a.val < k ∧ c a = i
  change x i + (s (t.val+1)).card = x i + (s t.val).card + _
  have ht : t ∉ s t.val := by simp [s]
  by_cases he : c t = i
  · have : s (t.val+1) = insert t (s t.val) := by
      ext u
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      rcases lt_trichotomy u t with h|rfl|h
      · simp [h.ne,show u.val < t.val from h,show u.val < t.val+1 by omega]
      · simp [he]
      · simp [h.ne',show ¬u.val < t.val+1 by omega,show ¬u.val < t.val by omega]
    rw [this,Finset.card_insert_of_notMem ht,ite_eq_left he,add_assoc]
  · have : s (t.val+1) = s t.val := by
      ext u
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hu : u = t
      · subst u; simp [he]
      · have h : u.val ≠ t.val := fun h => hu (Fin.ext h)
        omega
    rw [this,ite_eq_right he,add_zero]

end IsoComm.Chart.Stair
