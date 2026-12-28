import Proof.PairLift
import Mathlib.Tactic.DeriveFintype

/-!
# Degree-one words and pair rows

A word records one colour and one bounded x-exponent at each slot.
Order the exponents by their largest changed height, and resolve ties
by colours read in increasing order of height.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial

@[ext] structure Word (n r D : ℕ) where
  x : Fin n → Fin (D+1)
  c : Fin n → Fin r
  deriving Fintype

namespace Word

variable {n r D : ℕ} (m : Word n r D)

def height (i : Fin n) : ℕ := n * (m.x i).val + i.val

def attack (i j : Fin n) : Prop :=
  m.height i < m.height j ∧ m.height j < m.height i + n ∧ m.c j ≤ m.c i

def Pivot (i j : Fin n) : Prop := m.attack i j ∨ m.attack j i

def SameRow (i j : Fin n) (q : Word n r D) : Prop :=
  (∀ k, k ≠ i → k ≠ j → q.x k = m.x k ∧ q.c k = m.c k) ∧
    (q.x i).val + (q.x j).val = (m.x i).val + (m.x j).val ∧
    ((q.c i = m.c i ∧ q.c j = m.c j) ∨ (q.c i = m.c j ∧ q.c j = m.c i))

open scoped Classical in
def Row (i j : Fin n) : Finset (Word n r D) :=
  Finset.univ.filter (m.SameRow i j)

def Res (F : Word n r D → MvPolynomial (Fin n) ℂ) (m : Word n r D) (i j : Fin n) :
    MvPolynomial (Fin n) ℂ := ∑ q ∈ m.Row i j, F q

theorem pivot_comm (i j : Fin n) : m.Pivot i j ↔ m.Pivot j i := or_comm

theorem pivot_ne {i j : Fin n} (h : m.Pivot i j) : i ≠ j := by
  rintro rfl
  simp [Pivot,attack] at h

theorem row_comm (i j : Fin n) : m.Row i j = m.Row j i := by
  ext q
  simp only [Row, Finset.mem_filter, SameRow]
  grind

theorem res_comm (F : Word n r D → MvPolynomial (Fin n) ℂ) (m : Word n r D) (i j : Fin n) :
    Res F m i j = Res F m j i := by rw [Res, row_comm, ← Res]

@[simp] theorem mem_row {m q : Word n r D} {i j : Fin n} :
    q ∈ m.Row i j ↔ m.SameRow i j q := by simp [Row]

@[simp] theorem self_mem_row (i j : Fin n) : m ∈ m.Row i j := by simp [SameRow]

theorem height_strict {m q : Word n r D} {i j : Fin n} (h : m.x i < q.x j) :
    m.height i < q.height j := by
  have := Nat.mul_le_mul_left n (show (m.x i).val + 1 ≤ (q.x j).val from h)
  rw [Nat.mul_add, mul_one] at this
  unfold height
  omega

theorem height_slot {m q : Word n r D} {i j : Fin n} (h : m.height i = q.height j) :
    i = j := by
  rcases lt_trichotomy (m.x i) (q.x j) with h'|h'|h'
  · exact absurd h (height_strict h').ne
  · apply Fin.ext
    simpa [height,h'] using h
  · exact absurd h.symm (height_strict h').ne

theorem height_x {m q : Word n r D} {i : Fin n} :
    m.height i < q.height i ↔ m.x i < q.x i :=
  ⟨fun h => by
    rcases lt_trichotomy (m.x i) (q.x i) with h'|h'|h'
    · exact h'
    · simp [height,h'] at h
    · exact absurd h (height_strict h').not_gt,
    height_strict⟩

theorem height_eq {m q : Word n r D} (h : m.x = q.x) : m.height = q.height := by
  funext i
  simp [height,h]

variable (q p : Word n r D)

def LowerX : Prop := ∃ i, m.height i < q.height i ∧
  ∀ j, q.height j < m.height j → m.height j < q.height i

def LowerC : Prop := ∃ i, q.c i < m.c i ∧ ∀ j, m.height j < m.height i → m.c j = q.c j

def lower : Prop := m.LowerX q ∨ (m.x = q.x ∧ m.LowerC q)

theorem lower_irrefl : ¬ m.lower m := by simp [lower, LowerX, LowerC]

variable {m p q}

theorem LowerX.trans (h : m.LowerX p) (g : p.LowerX q) : m.LowerX q := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,g⟩ := g
  rcases le_or_gt (p.height i) (q.height j) with hl|hl
  · refine ⟨j, ?_, ?_⟩
    · by_cases e : p.height j < m.height j
      · exact (h j e).trans_le hl
      · omega
    · intro k hk
      by_cases e : p.height k < m.height k
      · exact (h k e).trans_le hl
      · have := g k (by omega)
        omega
  · have he : p.height i ≤ q.height i := by
      by_contra! k
      exact hl.not_ge (g i k).le
    refine ⟨i, hi.trans_le he, ?_⟩
    intro k hk
    by_cases e : p.height k < m.height k
    · exact (h k e).trans_le he
    · have := g k (by omega)
      omega

theorem lower_trans (h : m.lower p) (g : p.lower q) : m.lower q := by
  rcases h with h|⟨h,⟨i,hi,hc⟩⟩ <;> rcases g with g|⟨g,⟨j,hj,gc⟩⟩
  · exact Or.inl (h.trans g)
  · left
    unfold LowerX
    rw [← height_eq g]
    exact h
  · left
    unfold LowerX
    rw [height_eq h]
    exact g
  · right
    refine ⟨h.trans g,?_⟩
    rw [← height_eq h] at gc
    rcases lt_trichotomy (m.height i) (m.height j) with e|e|e
    · refine ⟨i, by rw [← gc i e]; exact hi, fun k hk =>
        (hc k hk).trans (gc k (hk.trans e))⟩
    · obtain rfl := height_slot e
      exact ⟨i,hj.trans hi,fun k hk => (hc k hk).trans (gc k hk)⟩
    · refine ⟨j,by rw [hc j e]; exact hj, fun k hk =>
        (hc k (hk.trans e)).trans (gc k hk)⟩

theorem lower_total (m q : Word n r D) (h : ¬m.lower q) (g : ¬q.lower m) : m = q := by
  have hx : m.x = q.x := by
    by_contra hn
    let S := Finset.univ.filter fun i => m.x i ≠ q.x i
    have hS : S.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨i,hi,hs⟩ := S.exists_max_image (fun i => max (m.height i) (q.height i)) hS
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with e|e
    · refine h (.inl ⟨i,height_strict e,?_⟩)
      intro j hj
      have hb := hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(height_x.mp hj).ne'⟩)
      rw [max_eq_left hj.le,max_eq_right (height_strict e).le] at hb
      exact lt_of_le_of_ne hb fun he => by obtain rfl := height_slot he; exact hj.ne' he
    · refine g (.inl ⟨i,height_strict e,?_⟩)
      intro j hj
      have hb := hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(height_x.mp hj).ne⟩)
      rw [max_eq_right hj.le,max_eq_left (height_strict e).le] at hb
      exact lt_of_le_of_ne hb fun he => by obtain rfl := height_slot he; exact hj.ne' he

  refine Word.ext hx ?_
  by_contra hn
  let S := Finset.univ.filter fun i => m.c i ≠ q.c i
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hs⟩ := S.exists_min_image m.height hS
  have hc (j : Fin n) (hj : m.height j < m.height i) : m.c j = q.c j :=
    not_ne_iff.mp (fun hne => hj.not_ge (hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with e|e
  · exact g (.inr ⟨hx.symm,i,e,by rw [← height_eq hx]; exact fun j hj => (hc j hj).symm⟩)
  · exact h (.inr ⟨hx,i,e,hc⟩)

instance : IsStrictTotalOrder (Word n r D) lower where
  trichotomous := lower_total
  irrefl := lower_irrefl
  trans _ _ _ := lower_trans

open scoped Classical in
instance : LinearOrder (Word n r D) := linearOrderOfSTO lower

theorem lt_iff : m < q ↔ m.lower q := Iff.rfl

end Word
end IsoComm.Chart
