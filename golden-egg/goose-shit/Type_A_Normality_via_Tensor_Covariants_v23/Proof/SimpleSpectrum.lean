import Proof.Basic
import Proof.Cyclic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Diagonalization and perturbations of matrices

Discriminants detect simple spectrum on a polynomial family. We use the
resultant of the characteristic polynomial and its derivative, including
the case of a matrix of size zero.
-/

noncomputable section
open Polynomial Matrix
namespace IsoComm.Density

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Family (n : ℕ) := Matrix (Fin n) (Fin n) ℂ[X]

variable {n : ℕ}

/-- Diagonal matrices in the basis determined by g. -/
def diagHom (g : GL (Fin n) ℂ) : (Fin n → ℂ) →ₐ[ℂ] Sq n where
  toFun a := g.val * diagonal a * (g⁻¹).val
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    change g.val * diagonal (fun i => a i + b i) * (g⁻¹).val = _
    rw [← diagonal_add, mul_add, add_mul]
  map_mul' a b := by
    change g.val * diagonal (fun i => a i * b i) * (g⁻¹).val = _
    rw [← diagonal_mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  commutes' c := by
    change g.val * diagonal (fun _ => c) * (g⁻¹).val = _
    rw [← smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc, g.mul_inv,
      Algebra.algebraMap_eq_smul_one]

theorem diagonalize {A : Sq n} (h : A.charpoly.Separable) :
    ∃ (g : GL (Fin n) ℂ) (d : Fin n → ℂ), Function.Injective d ∧ diagHom g d = A := by
  classical
  have hc : A.charpoly.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
      ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hc).symm
  let d (i : Fin n) : ℂ := (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have hev (i : Fin n) : Module.End.HasEigenvalue A.mulVecLin (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      ← Polynomial.mem_roots A.charpoly_monic.ne_zero]
    exact Multiset.mem_toFinset.mp (e i).property
  choose v hv using fun i => (hev i).exists_hasEigenvector
  let M : Sq n := Matrix.of fun i j => v j i
  have hM : IsUnit M := linearIndependent_col_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' A.mulVecLin d hd v hv)
  have hA : A * M = M * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm, Matrix.mul_apply]
    exact congrFun (hv j).apply_eq_smul i
  refine ⟨hM.unit, d, hd, ?_⟩
  change M * diagonal d * (hM.unit⁻¹).val = A
  rw [← hA]
  exact Units.mul_inv_cancel_right A hM.unit

theorem simultaneous_of_separable (A : Sq n) (p : ℂ[X]) (h : A.charpoly.Separable) :
    ∃ s : Param n, x s = aeval A p ∧ y s = A := by
  obtain ⟨g,d,_,hd⟩ := diagonalize h
  refine ⟨(g,aeval d p,d),?_,hd⟩
  rw [← hd, aeval_algHom_apply]
  rfl

/-- Specialization at a value of the family parameter. -/
def spec (t : ℂ) : Family n →ₐ[ℂ] Sq n := (aeval t).mapMatrix

theorem spec_apply (t : ℂ) (M : Family n) (i j : Fin n) :
    spec t M i j = (M i j).eval t := by
  change aeval t (M i j) = _
  rw [coe_aeval_eq_eval]

theorem spec_aeval (t : ℂ) (M : Family n) (p : ℂ[X]) :
    spec t (aeval M p) = aeval (spec t M) p :=
  (aeval_algHom_apply (spec t) M p).symm

def const (A : Sq n) : Family n := C.mapMatrix A

def line (A B : Sq n) : Family n := const A + (X : ℂ[X]) • const (B - A)

@[simp] theorem spec_const (t : ℂ) (A : Sq n) : spec t (const A) = A := by
  ext i j
  rw [spec_apply]
  exact Polynomial.eval_C

theorem spec_line (t : ℂ) (A B : Sq n) : spec t (line A B) = A + t • (B - A) := by
  ext i j
  rw [spec_apply, line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eval_add, eval_mul,
    eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change eval t (C (A i j)) + t * eval t (C ((B - A) i j)) = _
  rw [eval_C, eval_C]

@[simp] theorem spec_line_zero (A B : Sq n) : spec 0 (line A B) = A := by
  rw [spec_line, zero_smul, add_zero]

@[simp] theorem spec_line_one (A B : Sq n) : spec 1 (line A B) = B := by
  rw [spec_line, one_smul, add_sub_cancel]

theorem spec_det (t : ℂ) (M : Family n) : M.det.eval t = (spec t M).det := by
  rw [← coe_aeval_eq_eval]
  exact (aeval t).toRingHom.map_det M

def discr (M : Family n) : ℂ[X] := M.charpoly.resultant M.charpoly.derivative n (n-1)

theorem discr_ne_zero (M : Family n) (t : ℂ) :
    (discr M).eval t ≠ 0 ↔ (spec t M).charpoly.Separable := by
  let φ := (aeval t : ℂ[X] →ₐ[ℂ] ℂ).toRingHom
  have hφ : (spec t M).charpoly = M.charpoly.map φ := Matrix.charpoly_map M φ
  have hd : (spec t M).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have he : (discr M).eval t =
      (spec t M).charpoly.resultant (spec t M).charpoly.derivative := by
    rw [natDegree_derivative, hd, hφ, derivative_map, resultant_map_map]
    rw [← coe_aeval_eq_eval]
    rfl
  rw [he, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime (spec t M).charpoly_monic]
  rfl

/-- A nonzero polynomial cannot kill another polynomial over ℂ. -/
theorem polynomial_zero {P D : ℂ[X]} (hD : D.eval 1 ≠ 0)
    (h : ∀ t : ℂ, D.eval t ≠ 0 → P.eval t = 0) : P = 0 := by
  have hprod : D * P = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_zero]
    by_cases ht : D.eval t = 0
    · rw [ht, zero_mul]
    · rw [h t ht, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (fun hz => hD (by rw [hz, eval_zero]))

theorem simple_diagonal (n : ℕ) : ∃ D : Sq n, D.charpoly.Separable := by
  refine ⟨diagonal (fun i : Fin n => (i.val : ℂ)), ?_⟩
  rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  exact Nat.cast_injective.comp Fin.val_injective

end IsoComm.Density
