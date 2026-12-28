import Proof.PairArc
import Proof.Cleared

/-!
# The pair condition on a determinant numerator

Every polynomial numerator obtained by clearing a determinant power vanishes
to that order under a simultaneous collision of two columns and their two
eigenvalue coordinates. All specialization matrices, including singular ones,
are allowed.
-/

noncomputable section
open Matrix Polynomial
namespace IsoComm.Chart

variable {n r : ℕ}

def pairVar (i j : Fin n) (g : Matrix (Fin r) (Fin n) ℂ) (a b : Fin n → ℂ) (c u v : ℂ) :
    VarsR n r → ℂ[X]
  | .inl (r,k) => if k = j then C (c * g r i) + X * C (g r j) else C (g r k)
  | .inr (.inl k) => if k = j then C (a i) + X * C u else C (a k)
  | .inr (.inr k) => if k = j then C (b i) + X * C v else C (b k)

def pairPolynomial (i j : Fin n) (g : Matrix (Fin r) (Fin n) ℂ) (a b : Fin n → ℂ)
    (c u v : ℂ) (Q : PolyR n r) : ℂ[X] :=
  MvPolynomial.aeval (pairVar i j g a b c u v) Q

def PairDivisible (d : ℕ) (Q : PolyR n r) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g a b c u v, X ^ d ∣ pairPolynomial i j g a b c u v Q

open Arc.Pair

theorem eval_pair (i j : Fin n) (h : i ≠ j) (g : GL (Fin n) ℂ) (a b : Fin n → ℂ)
    (c u v : ℂ) (Q : Poly n) (t : ℂˣ) :
    (pairPolynomial i j g.val a b c u v Q).eval t.val =
      MvPolynomial.eval (sample (path i j h g a b c u v t)) Q := by
  unfold pairPolynomial
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, eval_C, MvPolynomial.eval_C]
  | add _ _ hP hQ => rw [map_add, eval_add, hP, hQ, map_add]
  | mul_X _ s hP =>
    rw [map_mul, MvPolynomial.aeval_X, eval_mul, hP, map_mul, MvPolynomial.eval_X]
    congr 1
    rcases s with ⟨r,k⟩ | (k | k) <;>
      simp only [pairVar, apply_ite (Polynomial.eval t.val), eval_add, eval_mul, eval_C,
        eval_X, path, sample, points, column i j h]

theorem Cleared.pair_GL {d : ℕ} {z : Norm n} {Q : Poly n}
    (hq : Cleared z d Q) (i j : Fin n) (h : i ≠ j)
    (g : GL (Fin n) ℂ) (a b : Fin n → ℂ) (c u v : ℂ) :
    X ^ d ∣ pairPolynomial i j g.val a b c u v Q := by
  let γ := path i j h g a b c u v
  refine Arc.along γ (path_poly i j h g a b c u v)
    (fun t => chartValue (γ t)) (fun t => chartValue_base (γ t)) (g.val.det ^ d • z)
    d _ (fun t => ?_)
  rw [eval_pair i j h, hq, path_det, mul_pow, map_smul, smul_eq_mul, mul_comm (g.val.det ^ d),
    mul_assoc]

theorem pair_regular (i j : Fin n) (a b : Fin n → ℂ)
    (c u v : ℂ) (Q : Poly n) :
    Cov.Regular ℂ (fun g : Cov.Mat n ℂ => pairPolynomial i j g a b c u v Q) := by
  have entry (r k : Fin n) :
      Cov.Regular ℂ (fun g : Cov.Mat n ℂ => C (g r k)) :=
    (Cov.Regular.linear (Matrix.entryLinearMap ℂ ℂ r k)).post
      (Polynomial.CAlgHom (R := ℂ) (A := ℂ)).toLinearMap
  have hvar (s : Vars n) :
      Cov.Regular ℂ (fun g : Cov.Mat n ℂ => pairVar i j g a b c u v s) := by
    rcases s with ⟨r,k⟩ | (k | k)
    · by_cases e : k = j
      · simp only [pairVar, ite_eq_left e, map_mul]
        exact ((Cov.Regular.const _).mul (entry r i)).add
          ((Cov.Regular.const _).mul (entry r j))
      · simp only [pairVar, ite_eq_right e]
        exact entry r k
    · simp only [pairVar]
      exact Cov.Regular.const _
    · simp only [pairVar]
      exact Cov.Regular.const _
  unfold pairPolynomial
  induction Q using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.aeval_C]; exact Cov.Regular.const _
  | add _ _ hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X _ s hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hP.mul (hvar s)

/-- The pair condition holds for every cleared numerator, for all specialization
matrices. Polynomial density removes the invertibility assumption. -/
theorem Cleared.pair {d : ℕ} {z : Norm n} {Q : Poly n} (hq : Cleared z d Q) :
    PairDivisible d Q := by
  intro i j h g a b c u v
  apply X_pow_dvd_iff.mpr
  intro e he
  have hreg := (pair_regular i j a b c u v Q).post (Polynomial.lcoeff ℂ e)
  exact hreg.ext_GL (Cov.Regular.const 0)
    (fun M => X_pow_dvd_iff.mp (hq.pair_GL i j h M a b c u v) e he) g

end IsoComm.Chart
