import Proof.V24ScalarFlat

/-!
# Differences of eigenvalues along the scalar projection

Evaluation of trace-zero coordinate classes gives the centered eigenvalues.
Subtracting two such coordinates removes the same scalar from both.
-/

noncomputable section
namespace IsoComm.V23.Hartogs
open Points Density
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} (hn : 0 < n)

lemma sl_coordinate_eval (x : Ambient n) (p : SLPoint n) :
    (slPointEquiv hn (Scalars.slCoordinate hn (slCoordinates n x))).val p =
      entries p.val x := by
  let f : SLPointCoord n := reducedEquiv (Subtype.val : SLPoint n → Point n)
    (Ideal.Quotient.mk _ (MvPolynomial.X x))
  change (slPointEquiv hn ((slPointEquiv hn).symm f)).val p = _
  rw [AlgEquiv.apply_symm_apply]
  exact (reducedEquiv_mk (Subtype.val : SLPoint n → Point n) (MvPolynomial.X x) p).trans
    (MvPolynomial.eval_X x)

lemma sl_first (i : Fin n) :
    Scalars.slCoordinate hn (eig1 (slCoordinates n) i) = slRestrict n (eigA i) := by
  apply (slPointEquiv hn).injective
  apply Subtype.ext
  funext p
  rw [eig1, sl_coordinate_eval, slPointEquiv_apply, atPoint_a]
  rfl

lemma sl_second (i : Fin n) :
    Scalars.slCoordinate hn (eig2 (slCoordinates n) i) = slRestrict n (eigB i) := by
  apply (slPointEquiv hn).injective
  apply Subtype.ext
  funext p
  rw [eig2, sl_coordinate_eval, slPointEquiv_apply, atPoint_b]
  rfl

lemma projection_first (i j : Fin n) :
    Scalars.projection hn (eig1 (slCoordinates n) i - eig1 (slCoordinates n) j) =
      eig1 (glCoordinates n) i - eig1 (glCoordinates n) j := by
  apply (coordinate n).injective
  rw [Scalars.projection_formula, map_sub, sl_first, sl_first, map_sub, map_sub,
    firstCoordinate, firstCoordinate]
  change centered n (eigA i) - centered n (eigA j) = _
  rw [centered_a, centered_a, sub_sub_sub_cancel_right]

lemma projection_second (i j : Fin n) :
    Scalars.projection hn (eig2 (slCoordinates n) i - eig2 (slCoordinates n) j) =
      eig2 (glCoordinates n) i - eig2 (glCoordinates n) j := by
  apply (coordinate n).injective
  rw [Scalars.projection_formula, map_sub, sl_second, sl_second, map_sub, map_sub,
    secondCoordinate, secondCoordinate]
  change centered n (eigB i) - centered n (eigB j) = _
  rw [centered_b, centered_b, sub_sub_sub_cancel_right]

end IsoComm.V23.Hartogs
