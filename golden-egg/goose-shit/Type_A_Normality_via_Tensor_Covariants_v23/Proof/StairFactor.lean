import Proof.Stair
import Proof.Walk

/-!
# Diagonal coefficient and column multiplicities

Every layered permutation uses each label once per layer. For the
original assignment the forbidden alternatives contribute exactly the
product of pair differences raised to the crossing counts.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open Equiv MvPolynomial
variable {n d m : ℕ}

def blockers (x : Fin n → ℕ) (c : Fin m → Fin n) (t : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => c t < j ∧ Ht x c t.val (c t) = Ht x c t.val j

@[simp] lemma mem_blockers {x : Fin n → ℕ} {c : Fin m → Fin n} {t : Fin m} {j : Fin n} :
    j ∈ blockers x c t ↔ c t < j ∧ Ht x c t.val (c t) = Ht x c t.val j := by
  simp [blockers]

theorem degree_color (e : Fin d × Fin n ≃ Fin m) (σ : Assign n d) (i : Fin n) :
    degree (color e σ) i = d := by
  rw [degree,Finset.card_filter,← e.sum_comp,Fintype.sum_prod_type]
  have he (l : Fin d) : (∑ j, if σ l j = i then (1 : ℕ) else 0) = 1 := by
    simpa using Equiv.sum_comp (σ l) (fun j => if j = i then (1 : ℕ) else 0)
  simp only [color_apply,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]

lemma blockers_step (x : Fin n → ℕ) (c : Fin m → Fin n) (t : Fin m) :
    (∏ j ∈ blockers x c t, (X (c t) - X j : MvPolynomial (Fin n) ℂ)) =
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
        if c t = i ∧ Ht x c t.val i = Ht x c t.val j then X i - X j else 1 := by
  rw [Finset.prod_eq_single (s := Finset.univ) (c t)]
  · rw [blockers,Finset.prod_filter,Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : c t < j <;> simp [h]
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem factor_blockers (x : Fin n → ℕ) (c : Fin m → Fin n) :
    factor (blockers x c) c =
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ cost x c i j := by
  rw [factor]
  simp only [blockers_step]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter,Finset.prod_const]
  rfl

end IsoComm.Chart.Stair
