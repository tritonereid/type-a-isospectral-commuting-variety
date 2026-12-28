import Proof.Criterion
import Proof.Pair
import Proof.Products

/-!
# A second reduction, to polynomial interpolation

The hypotheses refer only to polynomials in the entries of a generic matrix
and two lists of variables.
-/
noncomputable section
open MvPolynomial Matrix

namespace IsoComm.Chart

variable {n r : ℕ}

def Interpolation (n r d : ℕ) : Prop :=
  ∀ Q : PolyR n r,
    IsWeightedHomogeneous (columnWeight n r) Q (fun _ => d) →
    PairDivisible d Q → Generated d Q

theorem normal_of_interpolation (h : ∀ d, Interpolation n n d) :
    IsIntegrallyClosed (Coord n) := by
  apply (isIntegrallyClosed_iff (Rat n)).mpr
  intro z hz
  obtain ⟨d,Q,hQ,hw⟩ := exists_cleared (n := n) ⟨z,hz⟩
  obtain ⟨a,ha⟩ := descend_of_generated hQ (h d Q hw hQ.pair)
  exact ⟨a, congrArg Subtype.val ha⟩

theorem weight_apply (m : VarsR n r →₀ ℕ) (j : Fin n) :
    Finsupp.weight (columnWeight n r) m j = ∑ i, m (.inl (i,j)) := by
  rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [columnWeight, Pi.single_apply]

theorem interpolation_zero (n r : ℕ) : Interpolation n r 0 := by
  intro Q hw _
  rw [Q.as_sum]
  apply Generated.sum
  intro m hm
  have hw' := hw (MvPolynomial.mem_support_iff.mp hm)
  have he (i : Fin r) (j : Fin n) : m (.inl (i,j)) = 0 := by
    have h := congrFun hw' j
    rw [weight_apply] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp h i (Finset.mem_univ _)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [he, pow_zero, Finset.prod_const_one, one_mul]
  apply Generated.mul (e := 0) (Generated.const _)
  apply Generated.mul (e := 0)
  · exact Generated.prod_zero fun i _ => (Generated.varX i).pow_zero _
  · exact Generated.prod_zero fun i _ => (Generated.varY i).pow_zero _

theorem theorem11_of_interpolation
    (h : ∀ n, 2 < n → ∀ d, Interpolation n n (d+1)) : Theorem11 := by
  intro n hn
  rcases le_or_gt n 2 with hs|hs
  · exact main_small hn hs
  · apply (main_iff_normal hn).mpr
    apply normal_of_interpolation
    rintro (_|d)
    · exact interpolation_zero _ _
    · exact h n hs d

end IsoComm.Chart
