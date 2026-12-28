import Proof.V19CxFramePoint
import Proof.V19CovCycleLength

/-!
# Traces on normalized Hilbert charts

The interpolation identity diagonalizes the multiplication matrix wherever
the determinant is invertible. Multiplication by its adjugate gives the
same trace identity over the entire chart, including the exceptional locus.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Matrix Smooth Hilb.Frame
open Interpolation (box mat coeff values)
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {k : Type*} [Field k] [Algebra ℂ k]
    (a : ↥S) (f : A S →ₐ[ℂ] k)

abbrev E := Plane k ⧸ (Frame.point a f).1.val

lemma finite : Module.Finite k (E a f) :=
  Module.Finite.of_surjective (pointBasis a f).toLinearMap (pointBasis a f).surjective

lemma mono_trace (p q : ℕ) :
    (Strict.monMat a p q).trace = ∑ i, values S p q i := by
  have he : mat a * Strict.monMat a p q = diagonal (values S p q) * mat a := by
    ext i j : 1
    rw [Strict.mat_mul_monMat,diagonal_mul]
  have h := congrArg (fun M => Matrix.trace (M * (mat a).adjugate)) he
  change Matrix.trace (mat a * Strict.monMat a p q * (mat a).adjugate) =
    Matrix.trace (diagonal (values S p q) * mat a * (mat a).adjugate) at h
  rw [trace_mul_cycle,adjugate_mul,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,
    Matrix.mul_assoc,mul_adjugate,mul_smul_comm,Matrix.mul_one,Matrix.trace_smul,
    Matrix.trace_diagonal,smul_eq_mul,smul_eq_mul] at h
  exact mul_left_cancel₀ (Interpolation.det_ne a) h

lemma trace_basis (M : E a f →ₗ[k] E a f) :
    LinearMap.trace k (E a f) M =
      ∑ j, (pointBasis a f).symm (M (pointBasis a f (Pi.single j 1))) j := by
  rw [LinearMap.trace_eq_matrix_trace k ((Pi.basisFun k (Fin m)).map (pointBasis a f))]
  simp [Matrix.trace,LinearMap.toMatrix_apply]

lemma trace_col (p q : ℕ) :
    LinearMap.trace k (E a f) (LinearMap.mul k (E a f) (Ideal.Quotient.mk _ (mon p q))) =
    ∑ j, f (Smooth.col a (p + (box a j).1.val) (q + (box a j).2.val) j) := by
  rw [trace_basis]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pointBasis_single,LinearMap.mul_apply',← map_mul]
  have he : mon (T:=k) p q * mon (box a j).1.val (box a j).2.val =
      mon (p + (box a j).1.val) (q + (box a j).2.val) := by unfold mon; ring
  rw [he,pointBasis_mon]

lemma trace_sum (p q : ℕ) (g : U S →ₐ[ℂ] k) (hg : ∀ x, g (includeBase S x) = f x) :
    LinearMap.trace k (E a f) (LinearMap.mul k (E a f) (Ideal.Quotient.mk _ (mon p q))) =
    ∑ i, g (values S p q i) := by
  rw [trace_col,← map_sum g,← mono_trace a,Matrix.trace,map_sum]
  exact Finset.sum_congr rfl fun j _ => (hg (Smooth.col a (p + (box a j).1.val) (q + (box a j).2.val) j)).symm

end IsoComm.V19.Hilb.Cycle
