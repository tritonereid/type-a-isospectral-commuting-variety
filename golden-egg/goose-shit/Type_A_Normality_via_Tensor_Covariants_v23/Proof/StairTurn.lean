import Proof.StairCross

/-!
# Rotation of the diagonal coefficient

Only differences involving the former last label change their sign.
-/

noncomputable section
namespace IsoComm.Chart.Stair.Affine

open MvPolynomial
variable {n m d : ℕ}

private lemma prod_tail {R : Type*} [CommMonoid R] (Q : Fin (n+1) → Fin (n+1) → R) :
    (∏ i, ∏ j, if i < j then Q i j else 1) =
    (∏ i : Fin n, ∏ j : Fin n, if i < j then Q i.castSucc j.castSucc else 1) *
    (∏ i : Fin n, Q i.castSucc (Fin.last n)) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n+1), if Fin.last n < j then Q (Fin.last n) j else 1) = 1 :=
    Finset.prod_eq_one fun j _ => ite_eq_right (Fin.le_last j).not_gt
  rw [hlast,mul_one,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_last,Fin.castSucc_lt_castSucc_iff,↓reduceIte]

private lemma prod_head {R : Type*} [CommMonoid R] (Q : Fin (n+1) → Fin (n+1) → R) :
    (∏ i, ∏ j, if i < j then Q i j else 1) =
    (∏ i : Fin n, Q 0 i.succ) *
    (∏ i : Fin n, ∏ j : Fin n, if i < j then Q i.succ j.succ else 1) := by
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
  · rw [Fin.prod_univ_succ]
    simp only [lt_self_iff_false,Fin.succ_pos,↓reduceIte,one_mul]
  · rw [Fin.prod_univ_succ]
    simp only [Fin.not_lt_zero,Fin.succ_lt_succ_iff,↓reduceIte,one_mul]

def turnSign (x : Fin (n+1) → ℕ) (c : Fin m → Fin (n+1)) : ℂ :=
  ∏ i : Fin n, (-1 : ℂ) ^ cost x c i.castSucc (Fin.last n)

lemma factor_rotate (x : Fin (n+1) → ℕ) {c : Fin m → Fin (n+1)} (h : ∀ i, degree c i = d) :
    factor (blockers (levels x) (steps c)) (steps c) =
    C (turnSign x c) * rename (cycle n) (factor (blockers x c) c) := by
  rw [factor_blockers,factor_blockers]
  simp only [Finset.prod_filter]
  rw [prod_head,prod_tail (fun i j => (X i - X j : MvPolynomial (Fin (n+1)) ℂ)^cost x c i j)]
  simp only [turnSign,cost_succ,cost_zero x h,map_prod,map_mul,map_pow,map_sub,
    apply_ite (rename _),rename_X,map_one,cycle_cast,cycle_last]
  rw [← mul_assoc,mul_right_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow,map_neg,map_one]
  simp only [neg_one_mul,neg_sub]

end IsoComm.Chart.Stair.Affine
