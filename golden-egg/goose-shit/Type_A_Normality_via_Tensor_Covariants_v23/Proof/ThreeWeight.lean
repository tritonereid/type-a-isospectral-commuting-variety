import Proof.Fischer
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Grading lemmas for linear changes and division
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Fischer

variable {σ τ M : Type*} [AddCommMonoid M]

theorem weighted_map [Fintype σ] {w : σ → M} {v : τ → M} {P : Pol σ} {d : M}
    (φ : Pol σ →ₐ[ℂ] Pol τ) (h : IsWeightedHomogeneous w P d)
    (hf : ∀ s, IsWeightedHomogeneous v (φ (X s)) (w s)) :
    IsWeightedHomogeneous v (φ P) d := by
  rw [P.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod,
    show φ (C (P.coeff m)) = C (P.coeff m) from φ.commutes _,← h (mem_support_iff.mp hm),
    Finsupp.weight_eq_sum,← zero_add (∑ i, m i • w i)]
  refine (isWeightedHomogeneous_C v _).mul (IsWeightedHomogeneous.prod _ _ _ ?_)
  intro i _
  rw [map_pow]
  exact (hf i).pow _

theorem map_degree_le [Fintype σ] {P : Pol σ} (φ : Pol σ →ₐ[ℂ] Pol τ) (s : τ)
    (w : σ → ℕ) {d : ℕ} (h : ∀ m ∈ P.support, Finsupp.weight w m ≤ d)
    (hf : ∀ i, (φ (X i)).degreeOf s ≤ w i) : (φ P).degreeOf s ≤ d := by
  rw [P.as_sum,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod,
    show φ (C (P.coeff m)) = C (P.coeff m) from φ.commutes _]
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C,zero_add]
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans _ (h m hm)
  rw [Finsupp.weight_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow,smul_eq_mul]
  exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hf i))

variable {w : σ → ℕ} {P Q : Pol σ} {d e : ℕ}

theorem weighted_quotient (h : IsWeightedHomogeneous w (P*Q) d)
    (hP : IsWeightedHomogeneous w P e) (hne : P * Q ≠ 0) :
    e ≤ d ∧ IsWeightedHomogeneous w Q (d-e) := by
  classical
  have he (m : σ →₀ ℕ) (hm : Q.coeff m ≠ 0) : Finsupp.weight w m + e = d := by
    by_contra hk
    have hz := h.weightedHomogeneousComponent_ne _ hk
    rw [mul_comm P Q,weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hP
      (Nat.le_add_left _ _),Nat.add_sub_cancel] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right (left_ne_zero_of_mul hne)
    apply hm
    have h1 := congrArg (fun R : Pol σ => R.coeff m) h0
    simpa [coeff_weightedHomogeneousComponent] using h1
  obtain ⟨s,hs⟩ := support_nonempty.mpr (right_ne_zero_of_mul hne)
  refine ⟨by have := he s (mem_support_iff.mp hs); omega, ?_⟩
  intro m hm
  rw [← he m hm,Nat.add_sub_cancel]

theorem map_fixed_zero_weight {τ : Type*} (φ ψ : Pol σ →ₐ[ℂ] Pol τ)
    (h : IsWeightedHomogeneous w P 0) (he : ∀ i, w i = 0 → φ (X i) = ψ (X i)) :
    φ P = ψ P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hw := h (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply,Finsupp.sum] at hw
  rw [monomial_eq,Finsupp.prod,map_mul,map_mul,map_prod,map_prod]
  congr 1
  · exact (φ.commutes _).trans (ψ.commutes _).symm
  apply Finset.prod_congr rfl
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hw i hi
  rw [smul_eq_mul] at hz
  rw [map_pow,map_pow,he i ((mul_eq_zero.mp hz).resolve_left (Finsupp.mem_support_iff.mp hi))]

def Below (w : σ → ℕ) (d : ℕ) (P : Pol σ) : Prop :=
  ∀ m : σ →₀ ℕ, P.coeff m ≠ 0 → Finsupp.weight w m < d

theorem Below.zero (w : σ → ℕ) (d : ℕ) : Below w d 0 := by simp [Below]

theorem Below.mono {d' : ℕ} (h : Below w d P) (he : d ≤ d') : Below w d' P :=
  fun m hm => (h m hm).trans_le he

theorem Below.add (h : Below w d P) (k : Below w d Q) : Below w d (P+Q) := by
  intro m hm
  by_cases hP : P.coeff m = 0
  · exact k _ fun hQ => hm (by simp [hP,hQ])
  · exact h m hP

theorem Below.sum {ι : Type*} {s : Finset ι} {f : ι → Pol σ}
    (h : ∀ i ∈ s, Below w d (f i)) : Below w d (∑ i ∈ s, f i) := by
  intro m hm
  rw [coeff_sum] at hm
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact h i hi _ he

theorem Below.mul (h : Below w d P) (k : ∀ m, Q.coeff m ≠ 0 → Finsupp.weight w m ≤ e) :
    Below w (d+e) (P*Q) := by
  classical
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have e : i+j = m := Finset.mem_antidiagonal.mp hij
  rw [← e,map_add]
  exact Nat.add_lt_add_of_lt_of_le (h _ (left_ne_zero_of_mul he)) (k _ (right_ne_zero_of_mul he))

theorem Below.mul_hom (h : Below w d P) (k : IsWeightedHomogeneous w Q e) :
    Below w (d+e) (P*Q) := h.mul fun _ hm => (k hm).le

theorem Below.hom_mul (h : IsWeightedHomogeneous w P d) (k : Below w e Q) :
    Below w (d+e) (P*Q) := by rw [mul_comm,add_comm]; exact k.mul_hom h

theorem below_monomial (φ : Pol σ →ₐ[ℂ] Pol σ) (hf : ∀ i, Below w (w i) (φ (X i) - X i))
    (m : σ →₀ ℕ) (a : ℂ) :
    Below w (Finsupp.weight w m) (φ (monomial m a) - monomial m a) := by
  classical
  have step (m : σ →₀ ℕ) (i : σ)
      (h : Below w (Finsupp.weight w m) (φ (monomial m a) - monomial m a)) :
      Below w (Finsupp.weight w (m + Finsupp.single i 1))
        (φ (monomial (m + Finsupp.single i 1) a) - monomial (m + Finsupp.single i 1) a) := by
    have hm : IsWeightedHomogeneous w (monomial m a) (Finsupp.weight w m) := by
      intro l hl
      rw [coeff_monomial] at hl
      split at hl
      · rename_i he; rw [he]
      · contradiction
    rw [map_add,Finsupp.weight_single,one_smul,monomial_add_single,pow_one,map_mul]
    have hb := (h.mul_hom (isWeightedHomogeneous_X ℂ w i)).add
      ((Below.hom_mul hm (hf i)).add (h.mul (fun j hj => (hf i _ hj).le)))
    convert hb using 1
    ring
  induction m using Finsupp.induction₂ with
  | zero =>
    rw [← C_apply,show φ (C a) = C a from φ.commutes _,sub_self]
    exact Below.zero _ _
  | add_single i k m _ _ h =>
    clear * - step h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Finsupp.single_add,← add_assoc]
      exact step _ _ ih

theorem below_subst (φ : Pol σ →ₐ[ℂ] Pol σ) (hf : ∀ i, Below w (w i) (φ (X i) - X i))
    (h : ∀ m ∈ P.support, Finsupp.weight w m ≤ d) : Below w d (φ P - P) := by
  rw [P.as_sum,map_sum,← Finset.sum_sub_distrib]
  exact Below.sum fun m hm => (below_monomial φ hf m _).mono (h m hm)

end IsoComm.Three
