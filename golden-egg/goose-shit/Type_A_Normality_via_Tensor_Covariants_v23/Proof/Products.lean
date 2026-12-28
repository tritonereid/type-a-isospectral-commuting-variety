import Proof.Cleared
import Proof.SimpleSpectrum

/-!
# Descent from products of decorated determinants

Substituting a commuting pair in a row monomial, then multiplying by the matrix
of eigenvectors, gives the corresponding decorated row. The determinant factor
therefore cancels on each product, and equality on the chart gives descent.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n : ℕ}

def sourceMatrix (rows : Fin n → Fin n) (a b : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (Coord n) :=
  Matrix.of fun i k => (Xmat n ^ a i * Ymat n ^ b i) (rows i) k

def detSource (rows : Fin n → Fin n) (a b : Fin n → ℕ) : Coord n :=
  (sourceMatrix rows a b).det

theorem eval_row_power (p : Param n) (a b : ℕ) :
    (value p).mapMatrix (Xmat n ^ a * Ymat n ^ b) * p.1.val =
    p.1.val * diagonal (p.2.1 ^ a * p.2.2 ^ b) := by
  rw [map_mul, map_pow, map_pow]
  change (Density.diagHom p.1 p.2.1 ^ a * Density.diagHom p.1 p.2.2 ^ b) * p.1.val = _
  rw [← map_pow, ← map_pow, ← map_mul]
  change _ * (p.1⁻¹).val * p.1.val = _
  rw [mul_assoc, Units.inv_mul, mul_one]

theorem eval_detTerm (p : Param n) (rows : Fin n → Fin n) (a b : Fin n → ℕ) :
    eval (sample p) (detTerm rows a b) = p.1.val.det * (detSource rows a b).val p := by
  change eval _ _ = _ * value p ((sourceMatrix rows a b).det)
  rw [detTerm, RingHom.map_det, AlgHom.map_det, mul_comm, ← det_mul]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_mul, map_pow, eval_X, sample]
  have he :
      ((value p).mapMatrix (sourceMatrix rows a b) * p.1.val) i j =
      ((value p).mapMatrix (Xmat n ^ a i * Ymat n ^ b i) * p.1.val) (rows i) j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [he, eval_row_power, Matrix.mul_diagonal, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, mul_assoc]

theorem Generated.representative {d : ℕ} {Q : Poly n} (hQ : Generated d Q) :
    ∃ a : Coord n, ∀ p : Param n, eval (sample p) Q = p.1.val.det ^ d * a.val p := by
  induction hQ with
  | zero d => exact ⟨0, fun p => by rw [map_zero]; exact (mul_zero _).symm⟩
  | const c =>
    refine ⟨algebraMap ℂ (Coord n) c, fun p => ?_⟩
    rw [eval_C, _root_.pow_zero, one_mul]
    rfl
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    refine ⟨a+b, fun p => ?_⟩
    rw [map_add, ha, hb, ← mul_add]
    rfl
  | x i _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨a * eigA i, fun p => ?_⟩
    rw [map_mul, ha, eval_X, mul_assoc]
    rfl
  | y i _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨a * eigB i, fun p => ?_⟩
    rw [map_mul, ha, eval_X, mul_assoc]
    rfl
  | det rows u v _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨a * detSource rows u v, fun p => ?_⟩
    rw [map_mul, ha, eval_detTerm, pow_succ, mul_mul_mul_comm]
    rfl

theorem descend_of_generated {z : Norm n} {d : ℕ} {Q : Poly n}
    (h : Cleared z d Q) (hQ : Generated d Q) :
    ∃ a : Coord n, algebraMap (Coord n) (Norm n) a = z := by
  obtain ⟨a,ha⟩ := hQ.representative
  refine ⟨a,chartValue_ext fun p => ?_⟩
  rw [chartValue_base]
  apply mul_left_cancel₀ (pow_ne_zero d (det_ne p.1))
  rw [← h, ← ha]

end IsoComm.Chart
