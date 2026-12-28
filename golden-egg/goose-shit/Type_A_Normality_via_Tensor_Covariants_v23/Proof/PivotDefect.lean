import Proof.Pivot
import Proof.Matching
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Prefix defect of the leading monomial at a pair

Use the order with xⱼ first, followed by the colours of column i and
finally yⱼ. The available number of coordinate differences is at least
the number of unmatched pairs in the ordered colour matching.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart
variable {n r d : ℕ} {i j : Fin n} {P : PolyR n r} {m : VarsR n r →₀ ℕ}

private theorem yDiff_order_le (h : i ≠ j) {Q : MvPolynomial (Fin n) ℂ} (hq : Q ≠ 0)
    {e : ℕ} (hd : (X j - X i) ^ e ∣ Q) : e ≤ degreeOf j Q := by
  have hn : (X j - X i : MvPolynomial (Fin n) ℂ) ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne h.symm)
  have h₁ : degreeOf j (X j - X i : MvPolynomial (Fin n) ℂ) = 1 := by
    rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simp [degreeOf_neg, degreeOf_X, h.symm]
  obtain ⟨R,rfl⟩ := hd
  rw [degreeOf_mul_eq (pow_ne_zero e hn) (right_ne_zero_of_mul hq),
    degreeOf_pow_eq _ _ _ hn, h₁, mul_one]
  exact Nat.le_add_right _ _

theorem AtPair.defect_le (hij : i ≠ j) (hp : AtPair i j d P)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) (hm : m ∈ P.support)
    (h1 : ∀ q ∈ P.support, q (xVar j) ≤ m (xVar j))
    (h2 : ∀ q ∈ P.support, q (xVar j) = m (xVar j) → ∀ c,
      (∀ a < c, q (gVar a i) = m (gVar a i)) → q (gVar c i) ≤ m (gVar c i))
    (h3 : ∀ q ∈ P.support, q (xVar j) = m (xVar j) →
      (∀ a, q (gVar a i) = m (gVar a i)) → q (yVar j) ≤ m (yVar j)) :
    defect (fun a => m (gVar a i)) (fun a => m (gVar a j)) ≤
      m (xVar j) + m (yVar j) := by
  have hmin : Pivot.XMinimal P m i j 0 := by
    intro q hq _ _ hs
    have := h1 q hq
    omega
  have hlex : Pivot.GLex P m i j := fun q hq hx _ => h2 q hq (hx j)
  have hne : yCoeff m P ≠ 0 := by
    refine MvPolynomial.ne_zero_iff.mpr ⟨yExp m, ?_⟩
    rw [coeff_yCoeff, withY_self]
    exact mem_support_iff.mp hm
  have hdeg : degreeOf j (yCoeff m P) ≤ m (yVar j) := by
    apply degreeOf_le_iff.mpr
    intro β hβ
    rw [mem_support_iff, coeff_yCoeff] at hβ
    simpa only [yVar,withY_y] using h3 _ (mem_support_iff.mpr hβ)
      (by simp [xVar]) (by simp [gVar])
  refine Finset.sup_le fun c _ => ?_
  have h := (yDiff_order_le hij hne (hp.pivot hw i j hij m 0 hmin hlex c)).trans hdeg
  rw [Nat.sub_zero] at h
  rw [add_comm]
  exact Nat.sub_le_iff_le_add.mp h

end IsoComm.Chart
