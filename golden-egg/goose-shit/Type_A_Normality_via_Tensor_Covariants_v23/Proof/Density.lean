import Proof.SimpleSpectrum

/-!
# Density of simultaneous diagonalizations among commuting pairs

We prove the vanishing-ideal formulation. First deform one matrix to simple
spectrum, carrying any fixed polynomial in the matrix along the deformation.
For an arbitrary commuting pair, deform the second matrix to a cyclic element
of the centralizer of the first. The cyclic locus contains a principal open
neighborhood, detected by the determinant of a polynomial frame. Both
deformations use only polynomial identities.
-/

noncomputable section
open Polynomial Matrix
namespace IsoComm.Density

variable {n : ℕ}

private theorem cyclic_of_col_det (A : Sq n) (v : Fin n → ℂ) (p : Fin n → ℂ[X])
    (M : Sq n) (hM : ∀ i j, M i j = (aeval A (p j) *ᵥ v) i) (hd : M.det ≠ 0) :
    CyclicColumn A v := by
  intro w
  have h : IsUnit M := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨c, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h w
  refine ⟨∑ j, c j • p j, ?_⟩
  rw [map_sum, Matrix.sum_mulVec]
  funext i
  rw [Finset.sum_apply]
  change (∑ j, _) = ∑ j, M i j * c j
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hM, mul_comm]

/-- A witness for cyclicity at one parameter gives a nonvanishing determinant,
and cyclicity at every point where the same determinant is nonzero. -/
theorem cyclic_open (A : Family n) {v : Fin n → ℂ} (h : CyclicColumn (spec 1 A) v) :
    ∃ D : ℂ[X], D.eval 1 ≠ 0 ∧ ∀ t : ℂ, D.eval t ≠ 0 → CyclicColumn (spec t A) v := by
  choose p hp using fun j => h ((1 : Sq n).col j)
  let M : Family n := Matrix.of fun i j => (aeval A (p j) *ᵥ (C ∘ v)) i
  have hM (t : ℂ) (i j : Fin n) : spec t M i j = (aeval (spec t A) (p j) *ᵥ v) i := by
    let φ := (aeval t : ℂ[X] →ₐ[ℂ] ℂ).toRingHom
    have he : ⇑φ ∘ (C ∘ v) = v := by
      funext k
      change aeval t (C (v k)) = v k
      rw [aeval_C]
      rfl
    change φ ((aeval A (p j) *ᵥ (C ∘ v)) i) = _
    rw [RingHom.map_mulVec, he, ← spec_aeval]
    rfl
  have hM₁ : spec 1 M = 1 := by
    ext i j
    rw [hM, hp, Matrix.col_apply]
  refine ⟨M.det, ?_, ?_⟩
  · rw [spec_det, hM₁, Matrix.det_one]
    exact one_ne_zero
  · intro t ht
    exact cyclic_of_col_det _ _ p _ (hM t) (by rwa [← spec_det])

abbrev Pair (n : ℕ) := Sq n × Sq n

/-- Pullback to every polynomial curve is polynomial. -/
def OnCurves (F : Pair n → ℂ) : Prop :=
  ∀ M N : Family n, ∃ P : ℂ[X], ∀ t : ℂ, P.eval t = F (spec t M, spec t N)

/-- Polynomials vanishing on simultaneous diagonalizations vanish when the
first member is any polynomial in the second member. -/
theorem vanishes_on_graph {F : Pair n → ℂ} (hF : OnCurves F)
    (hdiag : ∀ s : Param n, F (x s, y s) = 0) (A : Sq n) (p : ℂ[X]) :
    F (aeval A p, A) = 0 := by
  obtain ⟨B,hB⟩ := simple_diagonal n
  let M := line A B
  obtain ⟨P,hP⟩ := hF (aeval M p) M
  have hd : (discr M).eval 1 ≠ 0 :=
    (discr_ne_zero M 1).mpr (by simpa only [M, spec_line_one] using hB)
  have hz : P = 0 := by
    apply polynomial_zero hd
    intro t ht
    rw [hP, spec_aeval]
    obtain ⟨s,hx,hy⟩ := simultaneous_of_separable (spec t M) p ((discr_ne_zero M t).mp ht)
    simpa only [hx,hy] using hdiag s
  have h₀ := hP 0
  rw [hz, eval_zero, spec_aeval, show spec 0 M = A from spec_line_zero _ _] at h₀
  exact h₀.symm

/-- The unordered commuting variety is the Zariski closure of pairs in a
common diagonal basis, in the vanishing-ideal formulation. -/
theorem vanishes_on_commuting {F : Pair n → ℂ} (hF : OnCurves F)
    (hdiag : ∀ s : Param n, F (x s,y s) = 0) {A B : Sq n} (hAB : Commute A B) :
    F (A,B) = 0 := by
  obtain ⟨Q,v,hQ,hv⟩ := exists_matrix_cyclic_commuting A
  let M := line B Q
  have hv' : CyclicColumn (spec 1 M) v := by simpa only [M,spec_line_one] using hv
  obtain ⟨D,hD,hcyc⟩ := cyclic_open M hv'
  obtain ⟨P,hP⟩ := hF (const A) M
  have hz : P = 0 := by
    apply polynomial_zero hD
    intro t ht
    have hcomm : Commute A (spec t M) := by
      rw [show spec t M = _ from spec_line t B Q]
      exact hAB.add_right ((hQ.sub_right hAB).smul_right t)
    obtain ⟨p,hp⟩ := matrix_polynomial_of_cyclic (hcyc t ht) hcomm
    rw [hP, spec_const]
    simpa only [hp] using vanishes_on_graph hF hdiag (spec t M) p
  have h₀ := hP 0
  rw [hz, eval_zero, spec_const, show spec 0 M = B from spec_line_zero _ _] at h₀
  exact h₀.symm

end IsoComm.Density
