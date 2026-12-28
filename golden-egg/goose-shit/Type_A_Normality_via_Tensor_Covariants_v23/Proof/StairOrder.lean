import Proof.StairPoly
import Proof.StairFactor

/-!
# Ordering polarized paths

Compare initial levels by their largest changed value, breaking a tie
by the column index. Read the steps chronologically if the levels agree.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ}

def ht (x : Fin n → ℕ) (i : Fin n) := n*x i+i.val

def Before (z x : Fin n → ℕ) : Prop :=
  ∃ i, ht z i < ht x i ∧ ∀ j, ht x j < ht z j → ht z j < ht x i

def Earlier (x : Fin n → ℕ) (g c : Fin m → Fin n) : Prop :=
  ∃ t : Fin m, (∀ u<t, g u=c u) ∧
    n*Ht x c t.val (g t)+(g t).val < n*Ht x c t.val (c t)+(c t).val

def Lower (z a : Idx n m) : Prop :=
  Before z.1 a.1 ∨ (z.1 = a.1 ∧ Earlier a.1 z.2 a.2)

lemma lower_step {x : Fin n → ℕ} {g c : Fin m → Fin n} {t : Fin m}
    (he : ∀ u<t, g u = c u)
    (hlt : n*Ht x c t.val (g t)+(g t).val < n*Ht x c t.val (c t)+(c t).val) :
    Lower (x,g) (x,c) :=
  .inr ⟨rfl,t,he,hlt⟩

def Realize (d : ℕ) (a : Idx n m) : Prop :=
  ∃ (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ), a ∈ S ∧
    (∀ z ∈ S, ∀ i, degree z.2 i = d) ∧ (∀ z ∈ S, z ≠ a → Lower z a) ∧
    F a = factor (blockers a.1 a.2) a.2 ∧ Generated d (poly S F)

lemma lower_pair {i j : Fin n} (_hij : i < j) {z a : Idx n m} (hl : Lower z a)
    (he : ∀ k, k ≠ i → k ≠ j → z.1 k = a.1 k)
    (hx : z.1 i + z.1 j = a.1 i + a.1 j) :
    initial z.1 i j < initial a.1 i j ∨ (z.1 i = a.1 i ∧ Earlier a.1 z.2 a.2) := by
  rcases hl with ⟨k,hk,hs⟩|⟨h,hc⟩
  · left
    have hp (l : Fin n) : ht z.1 l < ht a.1 l ↔ z.1 l < a.1 l := by
      unfold ht
      rw [Nat.add_lt_add_iff_right,Nat.mul_lt_mul_left (Nat.zero_lt_of_lt i.isLt)]
    change max (ht z.1 i) (ht z.1 j) < max (ht a.1 i) (ht a.1 j)
    have hk' := (hp k).mp hk
    by_cases hi : k = i
    · subst k
      have hj : ht a.1 j < ht z.1 j := by
        unfold ht
        rw [Nat.add_lt_add_iff_right,Nat.mul_lt_mul_left (Nat.zero_lt_of_lt i.isLt)]; omega
      exact lt_of_lt_of_le (max_lt hk (hs j hj)) (le_max_left _ _)
    by_cases hj : k = j
    · subst k
      have hi' : ht a.1 i < ht z.1 i := by
        unfold ht
        rw [Nat.add_lt_add_iff_right,Nat.mul_lt_mul_left (Nat.zero_lt_of_lt i.isLt)]; omega
      exact lt_of_lt_of_le (max_lt (hs i hi') hk) (le_max_right _ _)
    exact (hk'.ne (he _ hi hj)).elim
  exact .inr ⟨congrFun h i,hc⟩

end IsoComm.Chart.Stair
