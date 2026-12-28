import Proof.StairThreeCost

/-!
# Crossing counts split at a change of order
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {i j : Fin 3} {l : Fin d}

open Separator Affine

lemma reverse_first (hij : i ≠ j) (he : ∀ l i, c (e (l,i)) = i) (h0 : x i ≤ x j)
    {s : Finset (Fin d)} (r : Fin d) (t : ℕ) (ht : t ≤ m)
    (hc : Ht x c t j < Ht x c t i) (f : ∀ l ∈ s, l ≠ r →
      ((e (l,j)).val < t ∧ Ht x c (e (l,j)).val j + 1 = Ht x c (e (l,j)).val i) ∨
      (t ≤ (e (l,i)).val ∧ Ht x c (e (l,i)).val i = Ht x c (e (l,i)).val j)) :
    s.card ≤ cost x c i j := by
  have hh : s.card + (crossings x c i j t).card ≤
      (down x c i j t).card + 1 + cost x c i j := by
    apply count_mixed e r j i
    intro l hl hr
    rcases f l hl hr with ⟨h,hg⟩|⟨h,hg⟩
    · exact .inl ⟨h,he l j,hg⟩
    · exact .inr ⟨h,he l i,hg⟩
  have hb := cross_balance x c hij t ht
  rw [ite_eq_right h0.not_gt,ite_eq_left hc] at hb
  omega

lemma forward_first (hij : i ≠ j) (he : ∀ l i, c (e (l,i)) = i)
    (hg : ∀ i, degree c i = d) (h0 : x j < x i)
    {s : Finset (Fin d)} (r : Fin d) (t : ℕ) (ht : t ≤ m)
    (hc : Ht x c t i ≤ Ht x c t j) (f : ∀ l ∈ s, l ≠ r →
      ((e (l,i)).val < t ∧ Ht x c (e (l,i)).val i = Ht x c (e (l,i)).val j) ∨
      (t ≤ (e (l,j)).val ∧ Ht x c (e (l,j)).val j + 1 = Ht x c (e (l,j)).val i)) :
    s.card ≤ cost x c i j := by
  have hh : s.card + (down x c i j t).card ≤
      (crossings x c i j t).card + 1 + cost x c i j := by
    rw [← reverse_cost x hg hij]
    apply count_mixed e r i j
    intro l hl hr
    rcases f l hl hr with ⟨h,hg⟩|⟨h,hg⟩
    · exact .inl ⟨h,he l i,hg⟩
    · exact .inr ⟨h,he l j,hg⟩
  have hb := cross_balance x c hij t ht
  rw [ite_eq_left h0,ite_eq_right hc.not_gt] at hb
  omega

end IsoComm.Chart.Stair.Three
