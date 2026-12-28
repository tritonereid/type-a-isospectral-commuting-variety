import Proof.Points
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint spectra via common flags

A common eigenvector supplies the first step of a flag. Induction on the
remaining block gives a single basis in which both matrices are upper
triangular. Their diagonal entries give the joint eigenvalues with exactly
the multiplicities in the characteristic-pencil definition.
-/

noncomputable section
open Matrix Polynomial
namespace IsoComm
namespace Density

variable {n : ℕ}

/-- A simultaneous change of basis, taking coordinates in the basis g. -/
def inBasis (g : GL (Fin n) ℂ) (A : Sq n) := (g⁻¹).val * A * g.val

theorem inBasis_mul (g : GL (Fin n) ℂ) (A B : Sq n) :
    inBasis g (A * B) = inBasis g A * inBasis g B := by
  simp only [inBasis, Matrix.mul_assoc, Units.mul_inv_cancel_left]

theorem inBasis_commute (g : GL (Fin n) ℂ) {A B : Sq n} (h : Commute A B) :
    Commute (inBasis g A) (inBasis g B) := by
  change inBasis g A * inBasis g B = inBasis g B * inBasis g A
  rw [← inBasis_mul, ← inBasis_mul, h.eq]

theorem inBasis_trans (g h : GL (Fin n) ℂ) (A : Sq n) :
    inBasis (g * h) A = inBasis h (inBasis g A) := by
  simp only [inBasis, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

private theorem common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {x y : Module.End ℂ V} (h : Commute x y) :
    ∃ (v : V) (a b : ℂ), v ≠ 0 ∧ x v = a • v ∧ y v = b • v := by
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue x
  let E := Module.End.eigenspace x a
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr ha
  have hy : ∀ v ∈ E, y v ∈ E := by
    intro v hv
    have h₁ := Module.End.mem_eigenspace_iff.mp hv
    rw [show E = _ from rfl, Module.End.mem_eigenspace_iff, ← mul_apply_eq_comp, h.eq,
      mul_apply_eq_comp, h₁, map_smul]
  obtain ⟨b,hb⟩ := Module.End.exists_eigenvalue (y.restrict hy)
  obtain ⟨v,hv⟩ := hb.exists_hasEigenvector
  refine ⟨v.val, a, b, ?_, Module.End.mem_eigenspace_iff.mp v.property, ?_⟩
  · exact fun hv0 => hv.2 (Subtype.ext hv0)
  · exact congrArg Subtype.val hv.apply_eq_smul

private theorem basis_first {v : Fin (n+1) → ℂ} (hv : v ≠ 0) :
    ∃ g : GL (Fin (n+1)) ℂ, g.val.col 0 = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let M := (1 : Sq (n+1)).updateCol i v
  have hd : M.det ≠ 0 := by
    rw [show M = _ from rfl, ← Matrix.cramer_apply, Matrix.cramer_one]
    exact hi
  let g := GeneralLinearGroup.mkOfDetNeZero M hd
  refine ⟨reorderBasis (Equiv.swap 0 i) g, ?_⟩
  funext j
  change M j (Equiv.swap 0 i 0) = _
  rw [Equiv.swap_apply_left]
  exact Matrix.updateCol_self

/-- The first coordinate line is invariant. -/
private def Stable (M : Sq (n+1)) := ∀ i : Fin n, M i.succ 0 = 0

private theorem stable_basis {g : GL (Fin (n+1)) ℂ} {A : Sq (n+1)} {a : ℂ}
    (he : A *ᵥ g.val.col 0 = a • g.val.col 0) : Stable (inBasis g A) := by
  have hc (N M : Sq (n+1)) : (N * M).col 0 = N *ᵥ M.col 0 := rfl
  have hu : (inBasis g A).col 0 = a • (1 : Sq (n+1)).col 0 := by
    rw [inBasis, Matrix.mul_assoc, hc, hc, he, Matrix.mulVec_smul, ← hc, g.inv_mul]
  intro i
  have h := congrFun hu i.succ
  simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fin.succ_ne_zero, ite_false, mul_zero] using h

private def tail (M : Sq (n+1)) : Sq n := M.submatrix Fin.succ Fin.succ

private theorem stable_mul {M N : Sq (n+1)} (hM : Stable M) (hN : Stable N) :
    Stable (M * N) := by
  intro i
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [hM i, hN _]

private theorem tail_mul {M : Sq (n+1)} (hM : Stable M) (N : Sq (n+1)) :
    tail (M * N) = tail M * tail N := by
  ext i j
  change (M * N) i.succ j.succ = _
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hM i, zero_mul, zero_add]
  rfl

private theorem tail_commute {M N : Sq (n+1)} (hM : Stable M) (hN : Stable N)
    (h : Commute M N) : Commute (tail M) (tail N) := by
  change tail M * tail N = tail N * tail M
  rw [← tail_mul hM, ← tail_mul hN, h.eq]

private def enlarge (M : Sq n) : Sq (n+1) :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => M i j)))

private theorem enlarge_mul (M N : Sq n) : enlarge M * enlarge N = enlarge (M * N) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [enlarge, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem enlarge_one : enlarge (1 : Sq n) = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [enlarge, Matrix.one_apply]
  exact Ne.symm (Fin.succ_ne_zero _)

private def extendBasis (g : GL (Fin n) ℂ) : GL (Fin (n+1)) ℂ where
  val := enlarge g.val
  inv := enlarge (g⁻¹).val
  val_inv := by rw [enlarge_mul, g.mul_inv, enlarge_one]
  inv_val := by rw [enlarge_mul, g.inv_mul, enlarge_one]

private theorem stable_enlarge (M : Sq n) : Stable (enlarge M) := fun _ => rfl

private theorem upper_of_tail {M : Sq (n+1)} (hM : Stable M) (hu : (tail M).IsUpperTriangular) :
    M.IsUpperTriangular := by
  intro i j h
  change j < i at h
  induction i using Fin.cases with
  | zero => exact False.elim (Fin.not_lt_zero _ h)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact hM i
    | succ j => exact hu (Fin.succ_lt_succ_iff.mp h)

private theorem upper_enlarge (g : GL (Fin n) ℂ) {M : Sq (n+1)} (hM : Stable M)
    (hu : (inBasis g (tail M)).IsUpperTriangular) :
    (inBasis (extendBasis g) M).IsUpperTriangular := by
  let a := enlarge (g⁻¹).val
  let b := enlarge g.val
  have ha : Stable a := stable_enlarge _
  have hb : Stable b := stable_enlarge _
  change (a * M * b).IsUpperTriangular
  apply upper_of_tail (stable_mul (stable_mul ha hM) hb)
  rw [tail_mul (stable_mul ha hM), tail_mul ha]
  exact hu

/-- Simultaneous triangularization over ℂ, with the same change of basis
for both members of the commuting pair. -/
theorem simultaneous_triangular {A B : Sq n} (h : Commute A B) :
    ∃ g : GL (Fin n) ℂ, (inBasis g A).IsUpperTriangular ∧
      (inBasis g B).IsUpperTriangular := by
  induction n with
  | zero =>
    exact ⟨1, fun {i _} _ => Fin.elim0 i, fun {i _} _ => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v,a,b,hv,hA,hB⟩ := common_eigenvector (h.map Matrix.toLinAlgEquiv')
    obtain ⟨g,hg⟩ := basis_first hv
    have h₁ : Stable (inBasis g A) := stable_basis (a := a) (by rw [hg]; exact hA)
    have h₂ : Stable (inBasis g B) := stable_basis (a := b) (by rw [hg]; exact hB)
    obtain ⟨u,hu,hv'⟩ := ih (tail_commute h₁ h₂ (inBasis_commute g h))
    refine ⟨g * extendBasis u, ?_⟩
    rw [inBasis_trans, inBasis_trans]
    exact ⟨upper_enlarge u h₁ hu, upper_enlarge u h₂ hv'⟩

theorem flag_spectrum {A B : Sq n} (g : GL (Fin n) ℂ)
    (hA : (inBasis g A).IsUpperTriangular) (hB : (inBasis g B).IsUpperTriangular) :
    JointSpectrum A B (fun i => inBasis g A i i) (fun i => inBasis g B i i) := by
  intro u v
  have hu : (u • inBasis g A + v • inBasis g B).IsUpperTriangular := by
    intro i j hij
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hA hij, hB hij,
      smul_zero, smul_zero, zero_add]
  have h : inBasis g (u • A + v • B) = u • inBasis g A + v • inBasis g B := by
    rw [inBasis, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc]
    rfl
  have hc : (inBasis g (u • A + v • B)).charpoly = (u • A + v • B).charpoly := by
    rw [inBasis, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
  rw [← hc, h, Matrix.charpoly_of_isUpperTriangular _ hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

end Density

open Density

/-- The characteristic-pencil convention agrees with the diagonal entries
of a common flag, in any requested ordering. -/
theorem jointSpectrum_iff_flag {n : ℕ} {A B : Sq n} (h : Commute A B) (a b : Fin n → ℂ) :
    JointSpectrum A B a b ↔
      ∃ (g : GL (Fin n) ℂ) (σ : Equiv.Perm (Fin n)),
        (inBasis g A).IsUpperTriangular ∧ (inBasis g B).IsUpperTriangular ∧
        ∀ i, inBasis g A (σ i) (σ i) = a i ∧ inBasis g B (σ i) (σ i) = b i := by
  constructor
  · intro hs
    obtain ⟨g,hA,hB⟩ := simultaneous_triangular h
    obtain ⟨σ,hσ⟩ := hs.perm (flag_spectrum g hA hB)
    exact ⟨g,σ,hA,hB,hσ⟩
  · rintro ⟨g,σ,hA,hB,hσ⟩
    have ha : (fun i => inBasis g A i i) ∘ σ = a := funext fun i => (hσ i).1
    have hb : (fun i => inBasis g B i i) ∘ σ = b := funext fun i => (hσ i).2
    rw [← ha, ← hb]
    exact (flag_spectrum g hA hB).reorder σ

end IsoComm
