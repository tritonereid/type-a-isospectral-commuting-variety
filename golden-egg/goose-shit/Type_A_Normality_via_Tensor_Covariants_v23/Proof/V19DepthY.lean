import Proof.Action
import Proof.RowOps
import Mathlib.RingTheory.Flat.Basic

/-! The second-coordinate polynomial ring and its actions in §4. -/
noncomputable section
namespace IsoComm.V19
open MvPolynomial Chart.Row
variable {n : ℕ}

abbrev Y (n : ℕ) := MvPolynomial (Fin n) ℂ

def bMap (n : ℕ) : Y n →ₐ[ℂ] Norm n :=
  aeval fun i => algebraMap (Coord n) (Norm n) (eigB i)

def bCoeff (n : ℕ) : Y n →ₐ[ℂ] Coeff n := rename Sum.inr

scoped instance yNormAlgebra : Algebra (Y n) (Norm n) :=
  (bMap n).toRingHom.toAlgebra

scoped instance yCoeffAlgebra : Algebra (Y n) (Coeff n) :=
  (bCoeff n).toRingHom.toAlgebra

@[simp] theorem bMap_X (i : Fin n) :
    bMap n (X i) = algebraMap (Coord n) (Norm n) (eigB i) := aeval_X _ _

@[simp] theorem bCoeff_X (i : Fin n) : bCoeff n (X i) = X (.inr i) := rename_X _ _

theorem ysmulNorm (a : Y n) (x : Norm n) : a • x = bMap n a * x := rfl
theorem ysmulCoeff (a : Y n) (x : Coeff n) : a • x = bCoeff n a * x := rfl

end IsoComm.V19
