import Proof.Retract
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Normality of a degree-zero subring of a multigraded polynomial ring

The projection to degree zero is linear with respect to multiplication by a
polynomial of degree zero. This projection reflects divisibility and therefore
allows normality to descend to the subring.
-/

noncomputable section
open MvPolynomial
namespace IsoComm

variable {σ K M : Type*} [Field K] [AddCommMonoid M] (w : σ → M)

/-- Multiplication by a polynomial of degree zero commutes with the degree-zero
projection. No order or cancellation is needed on the grading monoid. -/
theorem proj_zero_mul {a : MvPolynomial σ K} (ha : a.IsWeightedHomogeneous w 0)
    (z : MvPolynomial σ K) :
    weightedHomogeneousComponent w 0 (a * z) = a * weightedHomogeneousComponent w 0 z := by
  induction z using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r =>
    have hz := isWeightedHomogeneous_monomial w d r rfl
    have hm := ha.mul hz
    rw [zero_add] at hm
    by_cases h : Finsupp.weight w d = 0
    · rw [h] at hz hm
      rw [hm.weightedHomogeneousComponent_same, hz.weightedHomogeneousComponent_same]
    · rw [hm.weightedHomogeneousComponent_ne _ (Ne.symm h),
        hz.weightedHomogeneousComponent_ne _ (Ne.symm h), mul_zero]

/-- Any embedded subring equal to the degree-zero part is integrally closed. -/
theorem normal_of_degree_zero {A : Type*} [CommRing A] (i : A →+* MvPolynomial σ K)
    (hi : Function.Injective i)
    (hforward : ∀ a, (i a).IsWeightedHomogeneous w 0)
    (hback : ∀ p : MvPolynomial σ K, p.IsWeightedHomogeneous w 0 → ∃ a, i a = p) :
    IsIntegrallyClosed A := by
  apply integrallyClosed_of_dvd i hi
  rintro a b ⟨z, hz⟩
  obtain ⟨c, hc⟩ := hback (weightedHomogeneousComponent w 0 z)
    (weightedHomogeneousComponent_isWeightedHomogeneous 0 z)
  refine ⟨c, hi ?_⟩
  rw [map_mul, hc, ← proj_zero_mul w (hforward b), ← hz,
    (hforward a).weightedHomogeneousComponent_same]

end IsoComm
