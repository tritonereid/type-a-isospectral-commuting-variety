import Proof.Walk

/-!
# Counting the tests needed for a pair of columns

Before the cut we mark each step assigned to the currently larger column
(with the index breaking ties). Increments of the maximum of the ordinary
levels count these marks together with the crossings.
-/

namespace IsoComm.Chart.Stair
namespace Separator
variable {n r : ℕ} (x : Fin n → ℕ) (c : Fin r → Fin n) (i j : Fin n)

def marked (k : Fin r) : Prop :=
  (c k = i ∧ Ht x c k.val j < Ht x c k.val i) ∨
  (c k = j ∧ Ht x c k.val i ≤ Ht x c k.val j)

instance (k : Fin r) : Decidable (marked x c i j k) := by unfold marked; infer_instance

def before (P : Fin r → Prop) [DecidablePred P] (t : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun k => k.val < t ∧ P k

lemma before_succ (P : Fin r → Prop) [DecidablePred P] (t : Fin r) :
    (before P (t.val+1)).card = (before P t.val).card + if P t then 1 else 0 := by
  have he : before P (t.val+1) =
      if P t then insert t (before P t.val) else before P t.val := by
    ext u
    by_cases hu : u = t
    · subst u; split <;> simp_all [before]
    have huv : u.val ≠ t.val := fun h => hu (Fin.ext h)
    have hlt : u.val < t.val+1 ↔ u.val < t.val := by omega
    split <;> simp [before,hu,hlt]
  rw [he]
  split
  · rw [Finset.card_insert_of_notMem]
    simp [before]
  · simp

def crossings (t : ℕ) :=
  before (fun k : Fin r => c k = i ∧ Ht x c k.val i = Ht x c k.val j) t

lemma count_before {i j : Fin n} (hij : i < j) (t : ℕ) (ht : t ≤ r) :
    max (Ht x c t i) (Ht x c t j) =
      max (x i) (x j) + (before (marked x c i j) t).card + (crossings x c i j t).card := by
  induction t with
  | zero => simp [crossings,before]
  | succ t ih =>
    have htr : t < r := ht
    let s : Fin r := ⟨t,htr⟩
    have h := ih htr.le
    change max (Ht x c (s.val+1) i) (Ht x c (s.val+1) j) =
      max (x i) (x j) + (before (marked x c i j) (s.val+1)).card +
        (crossings x c i j (s.val+1)).card
    rw [Ht_succ, Ht_succ, crossings, before_succ, before_succ]
    unfold crossings at h
    change max (Ht x c s.val i) (Ht x c s.val j) =
      max (x i) (x j) + (before (marked x c i j) s.val).card +
        (before (fun k : Fin r => c k = i ∧ Ht x c k.val i = Ht x c k.val j) s.val).card at h
    by_cases he : c s = i
    · simp only [marked,he,hij.ne,↓reduceIte,true_and,false_and,or_false]
      split_ifs <;> omega
    by_cases hf : c s = j
    · simp only [marked,hf,hij.ne',↓reduceIte,true_and,false_and,false_or]
      split_ifs <;> omega
    simp only [marked,he,hf,↓reduceIte,false_and,false_or]
    omega

def suffix (c : Fin r → Fin n) (t : ℕ) (k : Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun u => t ≤ u.val ∧ c u = k

lemma count_suffix (t : ℕ) :
    Ht x c t i + (suffix c t i).card = x i + degree c i := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : Fin r => c u = i) (fun u => u.val < t)
  simp only [Finset.filter_filter,not_lt] at h
  rw [Ht, suffix,degree,add_assoc,← h]
  simp only [and_comm]

end Separator
end IsoComm.Chart.Stair
