import Proof.RowDegree

/-!
# Simultaneous row grading

The weight of an exponent in a row is the sum of its matrix-entry
exponents in that row. The ordered eigenvalues have weight zero.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial

variable {n r : ℕ}

def rowWeights (n r : ℕ) (s : VarsR n r) : Fin r → ℕ := fun i => Row.rowWeight i s

lemma rowWeights_apply (m : VarsR n r →₀ ℕ) (i : Fin r) :
    Finsupp.weight (rowWeights n r) m i = ∑ j, m (.inl (i,j)) := by
  rw [← Row.weight_sum,Finsupp.weight_eq_sum,Finset.sum_apply,Finsupp.weight_eq_sum]
  rfl

lemma rowWeights_iff (P : PolyR n r) :
    IsWeightedHomogeneous (rowWeights n r) P (fun _ => 1) ↔
      ∀ i : Fin r, Row.subst (Row.double i) P = P + P := by
  constructor
  · intro h i
    apply MvPolynomial.ext
    intro m
    rw [Row.double_coeff,Row.weight_sum,← rowWeights_apply,AddMonoidAlgebra.coeff_add,
      _root_.add_apply]
    by_cases hm : P.coeff m = 0
    · simp [hm]
    · rw [h hm,pow_one,two_mul]
  · intro h m hm
    funext i
    rw [rowWeights_apply]
    exact Row.row_degree hm _ (h i)

end IsoComm.Chart
