import Proof.TwoColumn
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas

/-!
# Restriction to one multidegree and cancellation in the arc variable

A colour-preserving substitution does not mix the homogeneous summands. Thus
a common monomial in just one summand can be cancelled before estimating
vanishing order, provided its image is nonzero at zero.
-/

noncomputable section
namespace IsoComm
open MvPolynomial

variable {σ τ : Type*} {K : Type*} [Field K] {d : ℕ}

theorem X_pow_dvd_of_support (P : MvPolynomial σ K) (s : σ) (v : ℕ)
    (h : ∀ m ∈ P.support, v ≤ m s) : X s ^ v ∣ P := by
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  apply MvPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hm : Finsupp.single s v ≤ m
  · exact coeff_modMonomial_of_le _ hm
  rw [coeff_modMonomial_of_not_le _ hm]
  exact not_ne_iff.mp fun hne => hm (Finsupp.single_le_iff.mpr (h _ (mem_support_iff.mpr hne)))

namespace TwoColumn

theorem scale_dvd_of_support (w : σ → ℕ) (P : MvPolynomial σ K)
    (h : ∀ m ∈ P.support, d ≤ Finsupp.weight w m) :
    Polynomial.X ^ d ∣ scale w P := by
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  rw [scale_monomial]
  exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (h m hm)) _

namespace Change
open scoped Classical
variable (D : Change σ τ)

def part (m : σ →₀ ℕ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ q ∈ P.support with q.mapDomain D.colour = m.mapDomain D.colour,
    monomial q (P.coeff q)

lemma coeff_part (P : MvPolynomial σ K) (m q : σ →₀ ℕ) :
    (D.part m P).coeff q =
      if q.mapDomain D.colour = m.mapDomain D.colour then P.coeff q else 0 := by
  rw [part, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq, Finset.mem_filter]
  by_cases h : P.coeff q = 0 <;> simp [mem_support_iff, h]

lemma mem_part (P : MvPolynomial σ K) (m q : σ →₀ ℕ) :
    q ∈ (D.part m P).support ↔ q ∈ P.support ∧
      q.mapDomain D.colour = m.mapDomain D.colour := by
  rw [mem_support_iff, coeff_part, mem_support_iff]
  split <;> simp_all

lemma apply_part (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    D.apply (D.part m P) = D.part m (D.apply P) := by
  apply MvPolynomial.ext
  intro q
  rw [coeff_part, part, map_sum, coeff_sum]
  split
  · rename_i h
    conv_rhs => rw [P.as_sum, map_sum, coeff_sum]
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split
    · rfl
    · rename_i hv
      exact not_ne_iff.mp fun he => hv ((D.support v _ q he).1.symm.trans h)
  · rename_i h
    refine Finset.sum_eq_zero fun v hv => ?_
    exact not_ne_iff.mp fun he => h ((D.support v _ q he).1.trans
      (Finset.mem_filter.mp hv).2)

lemma part_dvd (w : σ → ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ)
    (h : Polynomial.X ^ d ∣ scale w (D.apply P)) :
    Polynomial.X ^ d ∣ scale w (D.apply (D.part m P)) := by
  rw [D.apply_part]
  refine scale_dvd_of_support _ _ fun q hq => ?_
  exact order_le_weight w _ _ h (mem_support_iff.mp ((D.mem_part _ _ q).mp hq).1)


/-- Order at an isolated monomial, after removing a common power of a marked
variable. It suffices for the power to be common in this one colour summand. -/
theorem stripped_order (w : σ → ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ)
    (z : σ) (v : ℕ) (hz : D.marked z) (hw : w z = 1)
    (h₀ : (scale w (D.apply (X z : MvPolynomial σ K))).eval 0 ≠ 0)
    (hd : Polynomial.X ^ d ∣ scale w (D.apply P)) (hm : m ∈ P.support)
    (hmin : ∀ q ∈ P.support, q.mapDomain D.colour = m.mapDomain D.colour → v ≤ q z)
    (huniq : ∀ q ∈ P.support, m.mapDomain D.colour = q.mapDomain D.colour →
      (∀ s, D.marked s → m s ≤ q s) → q = m) :
    d + v ≤ Finsupp.weight w (m.mapDomain D.head) := by
  have hdv := X_pow_dvd_of_support (D.part m P) z v fun q hq => by
    obtain ⟨hq,hc⟩ := (D.mem_part P m q).mp hq
    exact hmin q hq hc
  obtain ⟨R,hR⟩ := hdv
  have hd' : Polynomial.X ^ d ∣ scale w (D.apply R) := by
    have hc := D.part_dvd w P m hd
    rw [hR, map_mul, map_pow, map_mul, map_pow] at hc
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left _ ?_ hc
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
    exact pow_ne_zero _ h₀
  let b := Finsupp.single z v
  have hmem (p : σ →₀ ℕ) : p ∈ R.support ↔
      b + p ∈ P.support ∧ (b + p).mapDomain D.colour = m.mapDomain D.colour := by
    rw [← D.mem_part, hR, X_pow_eq_monomial, mem_support_iff, mem_support_iff,
      coeff_monomial_mul, one_mul]
  obtain ⟨l, hl⟩ := exists_add_of_le (show b ≤ m from
    Finsupp.single_le_iff.mpr (hmin m hm rfl))
  have hl' : l ∈ R.support := (hmem l).mpr (by rw [← hl]; exact ⟨hm,rfl⟩)
  have he : (D.apply R).coeff (l.mapDomain D.head) = R.coeff l := by
    apply D.isolated R l hl'
    intro q hq _ hmark
    obtain ⟨hq,hc⟩ := (hmem q).mp hq
    have eq := huniq (b+q) hq hc.symm (by
      intro s hs
      rw [hl, _root_.add_apply, _root_.add_apply]
      exact Nat.add_le_add_left (hmark _ hs) _)
    exact add_left_cancel (eq.trans hl)
  have ho : d ≤ Finsupp.weight w (l.mapDomain D.head) :=
    order_le_weight _ _ _ hd' (he.symm ▸ mem_support_iff.mp hl')
  rw [hl, Finsupp.mapDomain_add, map_add, show b = _ from rfl,
    Finsupp.mapDomain_single, Finsupp.weight_single, show D.head z = z from
      ite_eq_left hz, hw, smul_eq_mul, mul_one, add_comm v]
  exact Nat.add_le_add_right ho v

end Change
end TwoColumn
end IsoComm
