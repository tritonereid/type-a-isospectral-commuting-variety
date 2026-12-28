import Proof.FischerRows
import Proof.GeneratedPair
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The generic determinant and its vanishing ideal

A nonzero polynomial affine in each individual variable is squarefree.
The Nullstellensatz therefore identifies the vanishing ideal of the singular
matrices, even with arbitrary extra spectral coordinates, with the determinant
ideal. A factorization through one fewer row tests vanishing on this locus.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

namespace FischerRows

variable {σ : Type} {P Q : MvPolynomial σ ℂ}

theorem multiaffine_squarefree (hn : P ≠ 0) (h : ∀ i, degreeOf i P ≤ 1) :
    Squarefree P := by
  classical
  rintro Q ⟨R,rfl⟩
  have hq := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hr := right_ne_zero_of_mul hn
  have hd (i : σ) : degreeOf i Q = 0 := by
    specialize h i
    rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) hr, degreeOf_mul_eq hq hq] at h
    omega
  have he : Q = C (Q.coeff 0) := by
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · simp [hm]
    rw [coeff_C,ite_eq_right hm]
    apply notMem_support_iff.mp
    intro hmem
    exact hm (Finsupp.ext fun i => Nat.eq_zero_of_le_zero
      ((monomial_le_degreeOf i hmem).trans (hd i).le))
  have hn' : Q.coeff 0 ≠ 0 := by
    intro hz
    exact hq (by rw [he,hz,map_zero])
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hn').map C

theorem multiaffine_dvd [Finite σ] (hn : P ≠ 0) (h : ∀ i, degreeOf i P ≤ 1)
    (he : ∀ z : σ → ℂ, eval z P = 0 → eval z Q = 0) : P ∣ Q := by
  have hm : Q ∈ (Ideal.span {P}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have hp := mem_zeroLocus_iff.mp hz P (Ideal.subset_span (Set.mem_singleton P))
    rw [aeval_eq_eval] at hp ⊢
    exact he z hp
  obtain ⟨k,hk⟩ := hm
  have hk' := Ideal.mem_span_singleton.mp hk
  exact ((multiaffine_squarefree hn h).dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp
    (by rw [pow_succ]; exact dvd_mul_of_dvd_left hk' _)

variable {n : ℕ}

theorem det_gen (n : ℕ) : Generated 1 (G n).det := by
  simpa [G,detTerm] using Generated.term (id : Fin n → Fin n) 0 0

theorem det_ne_zero (n : ℕ) : (G n).det ≠ 0 := by
  intro h
  have hz := congrArg (eval (sample (1,0,0) : Vars n → ℂ)) h
  rw [RingHom.map_det,eval_G_sample,map_zero] at hz
  exact det_ne 1 hz

theorem det_affine (i : Vars n) : degreeOf i (G n).det ≤ 1 := by
  classical
  rw [det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hs : degreeOf i ((s.sign : ℤ) : Poly n) = 0 := by
    simpa using degreeOf_C ((s.sign : ℤ) : ℂ) i
  rw [hs,zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [G,of_apply,degreeOf_X]
  rcases i with ⟨a,b⟩|u
  · refine (Finset.sum_le_sum (g := fun j => if b = j then (1 : ℕ) else 0) ?_).trans ?_
    · intro j _
      split_ifs <;> simp_all
    · simp
  · simp

theorem singular_factor (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (h : A.det = 0) :
    ∃ (L : Fin (n+1) → Fin n → ℂ) (B : Matrix (Fin n) (Fin (n+1)) ℂ),
      Matrix.of L * B = A := by
  obtain ⟨x,hx,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let L (a : Fin (n+1)) (k : Fin n) :=
    if a = i then -(x i)⁻¹ * x (i.succAbove k) else if a = i.succAbove k then 1 else 0
  let B := Matrix.of fun (k : Fin n) j => A (i.succAbove k) j
  refine ⟨L,B,?_⟩
  ext a j
  rw [Matrix.mul_apply]
  by_cases ha : a = i
  · subst a
    have eq := congrFun he j
    rw [vecMul,dotProduct,Fin.sum_univ_succAbove _ i,Pi.zero_apply] at eq
    simp only [of_apply,L,B,ite_true,mul_assoc,← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq),neg_mul_neg,inv_mul_cancel_left₀ hi]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ha
    simp [L,B,ha,Fin.succAbove_right_injective.eq_iff,ite_mul]

end FischerRows
namespace FischerRows

variable {n : ℕ}

theorem det_dvd_of_act_zero (Q : Poly (n+1))
    (h : ∀ L : Fin (n+1) → Fin n → ℂ, act L Q = 0) : (G (n+1)).det ∣ Q := by
  apply multiaffine_dvd (det_ne_zero _) det_affine
  intro z hz
  rw [RingHom.map_det,eval_G] at hz
  obtain ⟨L,B,he⟩ := singular_factor _ hz
  let w := fun u => z (.inr u)
  have hQ := eval_act L B w Q
  rw [h L,map_zero,he] at hQ
  have hv : values (Matrix.of (fun i j => z (.inl (i,j)))) w = z := by
    funext s
    rcases s with ⟨a,b⟩|u <;> rfl
  exact hv ▸ hQ.symm

open Arc.Pair

theorem det_arc (i j : Fin n) (h : i ≠ j) (g : GL (Fin n) ℂ) (a b : Fin n → ℂ) (c u v : ℂ) :
    pairPolynomial i j g.val a b c u v (G n).det =
      Polynomial.X * Polynomial.C g.val.det := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ht : t = 0
  · simp [ht]
  have e := eval_pair i j h g a b c u v (G n).det (Units.mk0 t ht)
  rw [RingHom.map_det,eval_G_sample,path_det] at e
  change Polynomial.eval t (pairPolynomial i j g.val a b c u v (G n).det) = g.val.det * t at e
  rw [e,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,mul_comm t g.val.det]

theorem det_pair {d : ℕ} {Q : Poly n}
    (hQ : PairDivisible (d+1) ((G n).det * Q)) : PairDivisible d Q := by
  intro i j h g a b c u v
  apply Polynomial.X_pow_dvd_iff.mpr
  intro e he
  have hreg := (pair_regular i j a b c u v Q).post (Polynomial.lcoeff ℂ e)
  apply hreg.ext_GL (Cov.Regular.const 0) _ g
  intro M
  have hD := hQ i j h M.val a b c u v
  rw [pairPolynomial,map_mul,← pairPolynomial,← pairPolynomial,det_arc i j h,
    pow_succ',mul_assoc,mul_dvd_mul_iff_left Polynomial.X_ne_zero,
    ((isUnit_iff_ne_zero.mpr (det_ne M)).map Polynomial.C).dvd_mul_left] at hD
  exact Polynomial.X_pow_dvd_iff.mp hD e he

theorem det_weight {d : ℕ} {Q : Poly n}
    (hQ : IsWeightedHomogeneous (columnWeight n n) ((G n).det * Q) (fun _ => d+1)) :
    IsWeightedHomogeneous (columnWeight n n) Q (fun _ => d) := by
  apply weight_of_colRescale
  intro j
  have e := colRescale_of_weight hQ j 2
  rw [map_mul,colRescale_of_weight (det_gen n).weight,pow_one,pow_succ,map_mul,
    mul_comm (C ((2 : ℂ)^d)),mul_assoc (C (2 : ℂ)),
    mul_assoc (C (2 : ℂ))] at e
  apply mul_left_cancel₀ (det_ne_zero _)
  exact mul_left_cancel₀ (by simp : (C 2 : Poly n) ≠ 0)
    (by simpa only [mul_assoc,mul_left_comm] using e)

end FischerRows
open FischerRows

variable {n d : ℕ}

/-- At fixed determinant order, one fewer row suffices provided the
preceding order is known in the square case. -/
theorem Interpolation.succ_row (h : Interpolation (n+1) n (d+1))
    (hi : Interpolation (n+1) (n+1) d) : Interpolation (n+1) (n+1) (d+1) := by
  intro P hw hp
  obtain ⟨Q,hg,ho⟩ := project P (d+1)
  have hw' : IsWeightedHomogeneous (columnWeight (n+1) (n+1)) Q (fun _ => d+1) := by
    simpa using hw.sub hg.weight
  have hp' : PairDivisible (d+1) Q := by
    intro i j hij g a b c u v
    have h₁ := hp i j hij g a b c u v
    have h₂ := hg.pair i j hij g a b c u v
    simpa [pairPolynomial] using dvd_sub h₁ h₂
  have hres (L : Fin (n+1) → Fin n → ℂ) : act L Q = 0 :=
    project_restrict hg ho L (h _ (act_weight L hw) (act_pair L hp))
  obtain ⟨R,rfl⟩ := det_dvd_of_act_zero Q hres
  have hR := hi _ (det_weight hw') (det_pair hp')
  simpa [mul_comm] using hg.add (hR.mul (det_gen (n+1)))

/-- For positive matrix size, simultaneous interpolation in all degrees
only needs the case of rectangular matrices with one fewer row. -/
theorem interpolation_pred_rows_iff (n : ℕ) :
    (∀ d, Interpolation (n+1) n (d+1)) ↔ ∀ d r, Interpolation (n+1) r d := by
  constructor
  · intro h d r
    suffices hs : Interpolation (n+1) (n+1) d from hs.rows r
    induction d with
    | zero => exact interpolation_zero _ _
    | succ d ih => exact (h d).succ_row ih
  exact fun h d => h (d+1) n

theorem theorem11_of_pred_rows_interpolation
    (h : ∀ n, 1 < n → ∀ d, Interpolation (n+1) n (d+1)) : Theorem11 := by
  apply theorem11_of_interpolation
  rintro (_|n) hn d
  · omega
  exact (interpolation_pred_rows_iff n).mp (h n (by omega)) (d+1) _
end IsoComm.Chart
