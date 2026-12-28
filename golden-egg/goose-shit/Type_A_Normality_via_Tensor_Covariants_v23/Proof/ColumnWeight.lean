import Proof.Generated

/-!
# Column grading and rescaling

The scaling characterization tests multihomogeneity at just one scalar, since
distinct natural powers of two are distinct complex numbers.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial

variable {n r : ℕ}

def colRescale (j : Fin n) (u : ℂ) (s : VarsR n r) : PolyR n r :=
  C (u ^ columnWeight n r s j) * X s

theorem colRescale_monomial (j : Fin n) (u : ℂ) (m : VarsR n r →₀ ℕ) (a : ℂ) :
    aeval (colRescale j u) (monomial m a) =
      C (u ^ Finsupp.weight (columnWeight n r) m j) * monomial m a := by
  rw [aeval_monomial, monomial_eq, Finsupp.weight_eq_sum, Finset.sum_apply,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [colRescale, mul_pow, Finset.prod_mul_distrib, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Pi.smul_apply, smul_eq_mul]
  change C a * _ = _
  simp_rw [mul_comm (m _) (columnWeight _ _ _ j)]
  rw [mul_left_comm]

theorem coeff_colRescale (j : Fin n) (u : ℂ) (Q : PolyR n r) (m : VarsR n r →₀ ℕ) :
    (aeval (colRescale j u) Q).coeff m =
      u ^ Finsupp.weight (columnWeight n r) m j * Q.coeff m := by
  induction Q using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [colRescale_monomial, C_mul_monomial, coeff_monomial, coeff_monomial]
    by_cases h : m = e <;> simp [h]
  | add P Q hP hQ => rw [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hP, hQ, AddMonoidAlgebra.coeff_add, _root_.add_apply, mul_add]

theorem colRescale_of_weight {Q : PolyR n r} {w : Fin n → ℕ}
    (hQ : IsWeightedHomogeneous (columnWeight n r) Q w) (j : Fin n) (u : ℂ) :
    aeval (colRescale j u) Q = C (u ^ w j) * Q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_colRescale, coeff_C_mul]
  by_cases hm : Q.coeff m = 0
  · rw [hm, mul_zero, mul_zero]
  · rw [hQ hm]

theorem weight_of_colRescale {Q : PolyR n r} {w : Fin n → ℕ}
    (h : ∀ j, aeval (colRescale j 2) Q = C ((2 : ℂ) ^ w j) * Q) :
    IsWeightedHomogeneous (columnWeight n r) Q w := by
  intro m hm
  funext j
  have e := congrArg (fun P : PolyR n r => P.coeff m) (h j)
  rw [coeff_colRescale, coeff_C_mul] at e
  apply Nat.pow_right_injective (a := 2) le_rfl
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_right_cancel₀ hm e

end IsoComm.Chart
