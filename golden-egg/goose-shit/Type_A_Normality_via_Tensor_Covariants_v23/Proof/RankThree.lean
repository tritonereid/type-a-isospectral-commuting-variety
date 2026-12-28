import Proof.ThreeHighest
import Proof.ThreeExt
import Proof.DetCriterion

/-!
# Theorem 1.1 for three joint eigenvalues

An elementary proof via orthogonal projection, triangular changes of rows,
and interpolation on the three diagonals. There is no bound on the degree of
the normalized function or on the determinant denominator.
-/

noncomputable section
namespace IsoComm

namespace Three
open MvPolynomial Chart

variable {d : ℕ} {P : H}

theorem normal_u_translate (a : ℂ) : normal (C a) 0 = (normal 0 0).comp (shear 1 0 a) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|s)
  · fin_cases i <;> simp [normalVar]
  · cases s <;> simp [normalVar]

theorem normal_v_translate (t : D) (b : ℂ) :
    normal t (C b) = (normal t 0).comp (shear 2 0 b) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|s)
  · fin_cases i <;> simp [normalVar]
  · cases s <;> simp [normalVar]

theorem normal_skew (a : ℂ) :
    (skew a).comp (normal 0 0) = (normal 0 0).comp (shear 2 1 a) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|(j|j))
  · fin_cases i <;> fin_cases j <;> simp [normalVar,selectRow]
  · fin_cases j <;> simp [normalVar,selectRow]
  · fin_cases j <;> simp [normalVar,selectRow]

theorem Highest.translate (h : Highest d P) (t s : ℂ) :
    normal (C t) (C s) P = normal 0 0 P := by
  rw [normal_v_translate,AlgHom.comp_apply,h.shear 2 0 (by decide),
      normal_u_translate,AlgHom.comp_apply,h.shear 1 0 (by decide)]

theorem Highest.translate_u (h : Highest d P) (t : D) :
    normal t 0 P = normal 0 0 P := by
  apply MvPolynomial.funext
  intro v
  have he : (aeval (R := ℂ) v).comp (normal t 0) =
      (aeval v).comp (normal (C (eval v t)) 0) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|(j|j))
    · fin_cases i <;> simp [normalVar,aeval_eq_eval]
    · simp [normalVar]
    · simp [normalVar]
  rw [← aeval_eq_eval,← AlgHom.comp_apply,he,AlgHom.comp_apply,normal_u_translate,
    AlgHom.comp_apply,h.shear 1 0 (by decide),aeval_eq_eval]

theorem Highest.fixed (h : Highest d P) : Fixed (normal 0 0 P) := by
  intro a
  rw [← AlgHom.comp_apply,normal_skew,AlgHom.comp_apply,h.shear 2 1 (by decide)]

theorem Highest.generated (h : Highest d P) : Generated d P := by
  obtain ⟨m,hu⟩ := h.row_homogeneous 1
  obtain ⟨k,hv⟩ := h.row_homogeneous 2
  have hf := h.column.fit h.translate_u
  obtain ⟨Q,hQ,he⟩ := lift_fit (normal 0 0 P) (normal_good h.pair)
    (normal_u hu) (normal_v hv) h.fixed hf
  have heq : P = Q := slot_ext h.column (generated_good hQ).1
    (fun t s => (h.translate t s).trans (he t s).symm)
  exact heq.symm ▸ hQ

end Three

theorem Chart.interpolation_three (d : ℕ) : Chart.Interpolation 3 3 d := by
  intro P hw hp
  by_contra hn
  obtain ⟨Q,hQ⟩ := Three.highest_exists (Three.residual_exists hw hp hn)
  exact hQ.toResidual.not_generated hQ.ne hQ.generated

theorem normal_three : IsIntegrallyClosed (Coord 3) :=
  Chart.normal_of_interpolation Chart.interpolation_three

theorem main_three : Main 3 := (main_iff_normal (by decide)).mpr normal_three

end IsoComm
