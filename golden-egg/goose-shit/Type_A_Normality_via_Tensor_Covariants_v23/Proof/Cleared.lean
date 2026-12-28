import Proof.ColumnWeight
import Proof.Span

/-!
# Clearing a uniform determinant denominator on the normalization

The natural chart evaluates normalized functions on ordinary ordered eigenvalues
by undoing the determinant scaling in the polynomial chart. Clearing powers of
the determinant gives a polynomial on all matrices. Independent scaling of each
column shows that every column has the prescribed degree.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n : ℕ}

def unscale (p : Param n) : Param n :=
  (p.1, p.1.val.det⁻¹ • p.2.1, p.1.val.det⁻¹ • p.2.2)

@[simp] theorem scale_unscale (p : Param n) : scaleParam (unscale p) = p := by
  simp [scaleParam, unscale, smul_inv_smul₀ (det_ne p.1)]

@[simp] theorem unscale_scale (p : Param n) : unscale (scaleParam p) = p := by
  simp [scaleParam, unscale, inv_smul_smul₀ (det_ne p.1)]

def chartValue (p : Param n) : Norm n →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (sample (unscale p))).comp (normEmbed n)

theorem chartValue_base (p : Param n) (a : Coord n) :
    chartValue p (algebraMap (Coord n) (Norm n) a) = a.val p := by
  rw [chartValue, AlgHom.comp_apply, aeval_eq_eval, normEmbed_base]
  change eval _ (rep a) = _
  rw [eval_rep, scale_unscale]

theorem chartValue_scale (p : Param n) (z : Norm n) :
    chartValue (scaleParam p) z = eval (sample p) (normEmbed n z) := by
  rw [chartValue, AlgHom.comp_apply, aeval_eq_eval, unscale_scale]

theorem chartValue_ext {z z' : Norm n} (h : ∀ p : Param n, chartValue p z = chartValue p z') : z = z' := by
  apply normEmbed_injective n
  apply Chart.ext
  intro p
  rw [← chartValue_scale, ← chartValue_scale, h]

def Cleared (z : Norm n) (d : ℕ) (Q : Poly n) : Prop :=
  ∀ p : Param n, MvPolynomial.eval (sample p) Q = p.1.val.det ^ d * chartValue p z

/-- Every polynomial in the scaled coordinates can be written as a polynomial
in the original coordinates divided by one power of the determinant. -/
theorem clear_unscale (P : Poly n) :
    ∃ (d : ℕ) (Q : Poly n), ∀ p : Param n,
      eval (sample p) Q = p.1.val.det ^ d * eval (sample (unscale p)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun _ => by simp⟩
  | add P P' hP hP' =>
    obtain ⟨d,Q,hQ⟩ := hP
    obtain ⟨e,Q',hQ'⟩ := hP'
    refine ⟨d + e, (G n).det ^ e * Q + (G n).det ^ d * Q', fun p => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, RingHom.map_det, eval_G_sample,
      hQ, hQ', map_add, pow_add]
    ring
  | mul_X P s hP =>
    obtain ⟨d,Q,hQ⟩ := hP
    rcases s with ⟨i,j⟩ | (i | i)
    · refine ⟨d, Q * X (.inl (i,j)), fun p => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, hQ, mul_assoc]
      rfl
    · refine ⟨d+1, Q * X (.inr (.inl i)), fun p => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, hQ, pow_succ]
      change _ * p.2.1 i = _ * (_ * (p.1.val.det⁻¹ * p.2.1 i))
      have h := det_ne p.1
      field_simp
    · refine ⟨d+1, Q * X (.inr (.inr i)), fun p => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, hQ, pow_succ]
      change _ * p.2.2 i = _ * (_ * (p.1.val.det⁻¹ * p.2.2 i))
      have h := det_ne p.1
      field_simp

theorem clear_chartValue (z : Norm n) : ∃ (d : ℕ) (Q : Poly n), Cleared z d Q := by
  obtain ⟨d,Q,hQ⟩ := clear_unscale (normEmbed n z)
  refine ⟨d,Q,fun p => ?_⟩
  rw [chartValue, AlgHom.comp_apply, aeval_eq_eval, hQ]

def colUnit (j : Fin n) (u : ℂˣ) : GL (Fin n) ℂ :=
  GeneralLinearGroup.diagonal (fun k => if k = j then u else 1)

def stretch (p : Param n) (j : Fin n) (u : ℂˣ) : Param n := (p.1 * colUnit j u, p.2)

theorem colUnit_val (j : Fin n) (u : ℂˣ) :
    (colUnit j u).val = diagonal (fun k => if k = j then u.val else 1) := by
  unfold colUnit
  rw [GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext k
  split <;> rfl

theorem stretch_det (p : Param n) (j : Fin n) (u : ℂˣ) :
    (stretch p j u).1.val.det = p.1.val.det * u.val := by
  simp [stretch, colUnit_val, det_mul, det_diagonal]

theorem colUnit_comm (j : Fin n) (u : ℂˣ) (a : Fin n → ℂ) :
    (colUnit j u).val * diagonal a = diagonal a * (colUnit j u).val := by
  rw [colUnit_val, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem stretch_base (p : Param n) (j : Fin n) (u : ℂˣ) (a : Coord n) :
    a.val (stretch p j u) = a.val p := by
  have he (t : Fin n → ℂ) :
      (stretch p j u).1.val * diagonal t * ((stretch p j u).1⁻¹).val =
      p.1.val * diagonal t * (p.1⁻¹).val := by
    simp only [stretch, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
    rw [← mul_assoc (colUnit j u).val, colUnit_comm, mul_assoc,
      Units.mul_inv_cancel_left]
  rcases a with ⟨a,ha⟩
  change a (stretch p j u) = a p
  change a ∈ Algebra.adjoin ℂ (generators n) at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [IsoComm.x, he]; rfl
    · simp only [IsoComm.y, he]; rfl
    · rfl
    · rfl
  | algebraMap _ => rfl
  | add _ _ _ _ h k => rw [Pi.add_apply, Pi.add_apply, h, k]
  | mul _ _ _ _ h k => rw [Pi.mul_apply, Pi.mul_apply, h, k]

theorem eval_colRescale_var (p : Param n) (j : Fin n) (u : ℂˣ) (s : Vars n) :
    eval (sample p) (colRescale j u.val s) = sample (stretch p j u) s := by
  rw [colRescale, map_mul, eval_C, eval_X]
  rcases s with ⟨i,k⟩ | (i | i)
  · by_cases h : k = j <;>
      simp [sample, stretch, colUnit_val, columnWeight, h,
        Ne.symm, mul_comm]
  · simp [sample, stretch, columnWeight]
  · simp [sample, stretch, columnWeight]

theorem eval_colRescale (p : Param n) (j : Fin n) (u : ℂˣ) (P : Poly n) :
    eval (sample p) (aeval (colRescale j u.val) P) = eval (sample (stretch p j u)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eval_C]; exact eval_C _
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P s hP => rw [map_mul, aeval_X, map_mul, hP, eval_colRescale_var, map_mul, eval_X]

/-- Equality after multiplication by a nonzero denominator in the coordinate
ring determines the two polynomials. -/
theorem eq_of_eval_mul {P Q : Poly n} {b : Coord n} (hb : b ≠ 0)
    (h : ∀ p : Param n, eval (sample p) P * b.val p = eval (sample p) Q * b.val p) :
    P = Q := by
  obtain ⟨e,B,hB⟩ := clear_chartValue (algebraMap (Coord n) (Norm n) b)
  have hB' (p : Param n) : eval (sample p) B = p.1.val.det ^ e * b.val p := by
    rw [hB, chartValue_base]
  have hne : B ≠ 0 := by
    intro h0
    apply hb
    apply Subtype.ext
    funext p
    have eq := hB' p
    rw [h0, map_zero, eq_comm] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (det_ne p.1))
  apply mul_right_cancel₀ hne
  apply Chart.ext
  intro p
  rw [map_mul, map_mul, hB', mul_left_comm, h, mul_left_comm]

theorem Cleared.rescale {z : Norm n} {d : ℕ} {Q : Poly n} (hQ : Cleared z d Q)
    (j : Fin n) (u : ℂˣ) :
    aeval (colRescale j u.val) Q = C (u.val ^ d) * Q := by
  obtain ⟨a,b,hb,he⟩ := clear_norm z
  have h (p : Param n) : chartValue p z * b.val p = a.val p := by
    rw [← chartValue_base, ← chartValue_base, ← map_mul, he]
  apply eq_of_eval_mul hb
  intro p
  rw [eval_colRescale, map_mul, eval_C, hQ, hQ, stretch_det, mul_pow,
    mul_assoc, ← stretch_base p j u b, h, stretch_base, stretch_base, mul_assoc, mul_assoc,
    mul_assoc _ _ (b.val p), h, mul_left_comm]

theorem Cleared.homogeneous {z : Norm n} {d : ℕ} {Q : Poly n} (hQ : Cleared z d Q) :
    IsWeightedHomogeneous (columnWeight n n) Q (fun _ => d) := by
  apply weight_of_colRescale
  intro j
  exact hQ.rescale j (Units.mk0 2 (by norm_num))

theorem exists_cleared (z : Norm n) :
    ∃ (d : ℕ) (Q : Poly n), Cleared z d Q ∧
      IsWeightedHomogeneous (columnWeight n n) Q (fun _ => d) := by
  obtain ⟨d,Q,hQ⟩ := clear_chartValue z
  exact ⟨d,Q,hQ,hQ.homogeneous⟩

end IsoComm.Chart
