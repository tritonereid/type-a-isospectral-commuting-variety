import Proof.Generated
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Fischer form on complex polynomials

For a linear substitution the adjoint substitution is given by the conjugate
transpose. We work directly with the algebraic form on finite sums, and only
need orthogonal projection onto each finite degree truncation.
-/

noncomputable section
namespace IsoComm.Fischer
open MvPolynomial
open scoped ComplexConjugate

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

def fact (m : σ →₀ ℕ) : ℕ := ∏ s, (m s).factorial

theorem fact_pos (m : σ →₀ ℕ) : 0 < fact m :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem fact_succ (m : σ →₀ ℕ) (i : σ) :
    fact (m + Finsupp.single i 1) = fact m * (m i + 1) := by
  classical
  rw [fact, fact, ← Finset.prod_ite_eq' Finset.univ i (fun t => m t + 1) |>.trans
    (ite_eq_left (Finset.mem_univ i)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  by_cases h : s = i
  · subst s; simp [Nat.factorial_succ,mul_comm]
  · simp [h]

abbrev Pol (σ : Type*) := MvPolynomial σ ℂ

def form (P Q : Pol σ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * conj (Q.coeff m) * (fact m : ℂ)

theorem form_superset (P Q : Pol σ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    form P Q = ∑ m ∈ s, P.coeff m * conj (Q.coeff m) * (fact m : ℂ) := by
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm, zero_mul, zero_mul]

theorem symmetry (P Q : Pol σ) : form P Q = conj (form Q P) := by
  classical
  rw [form_superset P Q (P.support ∪ Q.support) Finset.subset_union_left,
    form_superset Q P _ (Finset.subset_union_right (s₁ := P.support)), map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp [mul_comm]

theorem definite {P : Pol σ} (h : form P P = 0) : P = 0 := by
  by_contra hn
  have hp : P.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    simpa using hn
  have hpos : 0 < ∑ m ∈ P.support, Complex.normSq (P.coeff m) * (fact m : ℝ) := by
    refine Finset.sum_pos (fun m hm => mul_pos
      (Complex.normSq_pos.mpr (mem_support_iff.mp hm)) (Nat.cast_pos.mpr (fact_pos m))) hp
  have h' := Complex.ofReal_ne_zero.mpr hpos.ne'
  apply h'
  change Complex.ofRealHom _ = 0
  rw [map_sum]
  simp only [map_mul, map_natCast, Complex.ofRealHom_eq_coe]
  simpa only [form, Complex.mul_conj] using h

@[simp] theorem zero_right (P : Pol σ) : form P 0 = 0 := by simp [form]

@[simp] theorem zero_left (P : Pol σ) : form 0 P = 0 := by simp [form]

theorem add_right (P Q R : Pol σ) : form P (Q + R) = form P Q + form P R := by
  simp [form, mul_add, add_mul, Finset.sum_add_distrib]

theorem add_left (P Q R : Pol σ) : form (P + Q) R = form P R + form Q R := by
  rw [symmetry, add_right, map_add, ← symmetry, ← symmetry]

theorem sub_right (P Q R : Pol σ) : form P (Q - R) = form P Q - form P R := by
  simp [form, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem sub_left (P Q R : Pol σ) : form (P - Q) R = form P R - form Q R := by
  rw [symmetry, sub_right, map_sub, ← symmetry, ← symmetry]

theorem smul_right (P Q : Pol σ) (a : ℂ) : form P (a • Q) = conj a * form P Q := by
  rw [form, form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul, map_mul]
  ring

theorem smul_left (P Q : Pol σ) (a : ℂ) : form (a • P) Q = a * form P Q := by
  rw [symmetry, smul_right, map_mul, starRingEnd_self_apply, ← symmetry]

theorem sum_right {ι : Type*} (P : Pol σ) (Q : ι → Pol σ) (s : Finset ι) :
    form P (∑ i ∈ s, Q i) = ∑ i ∈ s, form P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_right, ih]

theorem sum_left {ι : Type*} (P : ι → Pol σ) (Q : Pol σ) (s : Finset ι) :
    form (∑ i ∈ s, P i) Q = ∑ i ∈ s, form (P i) Q := by
  rw [symmetry, sum_right, map_sum]
  exact Finset.sum_congr rfl fun _ _ => (symmetry _ _).symm

theorem monomial_left (m : σ →₀ ℕ) (a : ℂ) (Q : Pol σ) :
    form (monomial m a) Q = a * conj (Q.coeff m) * (fact m : ℂ) := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · simp [form, support_monomial, ha]

theorem X_left (i : σ) (P Q : Pol σ) : form (P * X i) Q = form P (pderiv i Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [← pow_one (X i : Pol σ), ← monomial_add_single, monomial_left, monomial_left,
      coeff_pderiv, fact_succ]
    simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  | add P P' h k => rw [add_mul,add_left,add_left,h,k]

def linearSub (L : σ → τ → ℂ) : Pol σ →ₐ[ℂ] Pol τ :=
  aeval fun s => ∑ t, L s t • X t

omit [Fintype σ] in
@[simp] theorem linearSub_X (L : σ → τ → ℂ) (s : σ) :
    linearSub L (X s) = ∑ t, L s t • X t := aeval_X _ _

omit [Fintype σ] in
@[simp] theorem linearSub_C (L : σ → τ → ℂ) (a : ℂ) :
    linearSub L (C a) = C a := (linearSub L).commutes _

theorem linearSub_deriv (L : σ → τ → ℂ) (t : τ) (P : Pol σ) :
    pderiv t (linearSub L P) = ∑ s, L s t • linearSub L (pderiv s P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => rw [map_add,map_add,h,k]; simp [Finset.sum_add_distrib]
  | mul_X P i h =>
    have he : pderiv t (linearSub L (X i)) = C (L i t) := by
      rw [linearSub_X, map_sum]
      simp [pderiv_X, Pi.single_apply, Algebra.smul_def, algebraMap_eq]
    rw [map_mul, pderiv_mul, h, he, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, smul_add, Finset.sum_add_distrib, smul_mul_assoc]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [pderiv_X_self,map_one,mul_one,Algebra.smul_def,algebraMap_eq,mul_comm]
    · intro s _ hs; simp [pderiv_X_of_ne hs.symm]

omit [Fintype σ] in
theorem linearSub_constant (L : σ → τ → ℂ) (P : Pol σ) :
    constantCoeff (linearSub L P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => rw [map_add,map_add,h,k,map_add]
  | mul_X P i h => simp [constantCoeff_X, Algebra.smul_def]

theorem adjoint (L : σ → τ → ℂ) (P : Pol σ) (Q : Pol τ) :
    form (linearSub L P) Q = form P (linearSub (fun t s => conj (L s t)) Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a =>
    rw [linearSub_C, C_apply, C_apply, monomial_left, monomial_left,
      ← constantCoeff_eq, ← constantCoeff_eq, linearSub_constant]
    simp [fact]
  | add P P' h k => rw [map_add,add_left,add_left,h,k]
  | mul_X P i h =>
    rw [map_mul,linearSub_X,Finset.mul_sum,sum_left,X_left,linearSub_deriv,sum_right]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_smul_comm, smul_left,X_left,h,smul_right,starRingEnd_self_apply]

end IsoComm.Fischer
