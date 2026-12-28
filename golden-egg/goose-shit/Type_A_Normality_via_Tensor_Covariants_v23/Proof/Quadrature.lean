import Mathlib.LinearAlgebra.Lagrange
import Proof.Generated

/-!
# Algebraic integration of a polynomial homotopy

For polynomials of bounded degree the difference of endpoints is a fixed
finite weighted sum of the derivatives at integral nodes. The coefficients
are complex scalars and the formula remains true for polynomial-valued paths.
-/

noncomputable section
namespace IsoComm.Quadrature

open Polynomial
variable {N : ℕ}

def weight (N i : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N,
    (Lagrange.basis (Finset.range (N+1)) (Nat.cast : ℕ → ℂ) i).coeff k / (k+1 : ℂ)

theorem scalar (P : ℂ[X]) (hd : P.natDegree ≤ N) :
    P.eval 1 - P.eval 0 = ∑ i ∈ Finset.range (N+1), weight N i * P.derivative.eval (i : ℂ) := by
  have hd' : P.derivative.degree < ((Finset.range (N+1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (show P.derivative.natDegree < N+1 from
      lt_of_le_of_lt ((natDegree_derivative_le P).trans (Nat.sub_le _ _)) (Nat.lt_succ_of_le hd))
  have he := Lagrange.eq_interpolate (Nat.cast_injective (R := ℂ)).injOn hd'
  rw [Lagrange.interpolate_apply] at he
  calc
    P.eval 1 - P.eval 0 = ∑ k ∈ Finset.range N, P.coeff (k+1) := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) 1, ← coeff_zero_eq_eval_zero,
        Finset.sum_range_succ']
      simp
    _ = ∑ k ∈ Finset.range N, P.derivative.coeff k / (k+1 : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_derivative, mul_div_cancel_right₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
    _ = _ := by
      conv_lhs => rw [he]
      simp only [finsetSum_coeff, coeff_C_mul, div_eq_mul_inv, weight, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring

theorem polynomial {σ : Type*} (P : Polynomial (MvPolynomial σ ℂ)) (hd : P.natDegree ≤ N) :
    P.eval 1 - P.eval 0 = ∑ i ∈ Finset.range (N+1), weight N i • P.derivative.eval (i : MvPolynomial σ ℂ) := by
  apply MvPolynomial.funext
  intro x
  have h := scalar (P.map (MvPolynomial.eval x)) (natDegree_map_le.trans hd)
  rw [derivative_map] at h
  have he (Q : Polynomial (MvPolynomial σ ℂ)) (i : ℕ) :
      (Q.map (MvPolynomial.eval x)).eval (i : ℂ) = MvPolynomial.eval x (Q.eval i) := by
    rw [eval_map, ← map_natCast (MvPolynomial.eval x) i, eval₂_at_apply]
  have h0 := he P 0
  have h1 := he P 1
  rw [Nat.cast_zero, Nat.cast_zero] at h0
  rw [Nat.cast_one, Nat.cast_one] at h1
  rw [h0,h1] at h
  simp only [he] at h
  simpa only [map_sub, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C] using h

end IsoComm.Quadrature
