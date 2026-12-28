import Proof.Orbit
import Proof.Descent

/-!
# Entry spanning on the normalization of the simultaneous diagonalization chart

The normalization embeds into the full polynomial ring on the chart. The
conjugation action on this larger ring is explicitly rational: its matrix
variables transform by the inverse matrix, while both lists of eigenvalue
variables are multiplied by the determinant to compensate for the chart scaling.
The preceding polarization argument thus applies to every element.
-/

noncomputable section
open Matrix
namespace IsoComm

variable {n : ℕ}

namespace Chart

def shiftParam (g : GL (Fin n) ℂ) (p : Param n) : Param n :=
  (g⁻¹ * p.1, g.val.det • p.2.1, g.val.det • p.2.2)

theorem scale_shift (g : GL (Fin n) ℂ) (p : Param n) :
    scaleParam (shiftParam g p) = move g (scaleParam p) := by
  have h : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← det_mul, Units.inv_mul, det_one]
  simp only [scaleParam, shiftParam, move, Units.val_mul, det_mul, smul_smul,
    mul_right_comm _ p.1.val.det, h, one_mul]

def shift (g : GL (Fin n) ℂ) : Vars n → Poly n
  | .inl (i,j) => ∑ a, (g⁻¹).val i a • MvPolynomial.X (.inl (a,j))
  | .inr s => g.val.det • MvPolynomial.X (.inr s)

theorem eval_shift_var (g : GL (Fin n) ℂ) (p : Param n) (s : Vars n) :
    MvPolynomial.eval (sample p) (shift g s) = sample (shiftParam g p) s := by
  rw [← MvPolynomial.aeval_eq_eval]
  rcases s with ⟨i,j⟩ | (i | i) <;>
    simp [shift, shiftParam, sample, Matrix.mul_apply]

theorem eval_shift (g : GL (Fin n) ℂ) (p : Param n) (P : Poly n) :
    MvPolynomial.eval (sample p) (MvPolynomial.aeval (shift g) P) =
    MvPolynomial.eval (sample (shiftParam g p)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact MvPolynomial.eval_C _
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P s hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, hP, eval_shift_var, map_mul,
      MvPolynomial.eval_X]

theorem shift_base (g : GL (Fin n) ℂ) (a : Coord n) :
    MvPolynomial.aeval (shift g) (embed n a) = embed n (actCoord g a) := by
  apply Chart.ext
  intro p
  rw [eval_shift]
  change MvPolynomial.eval _ (rep a) = MvPolynomial.eval _ (rep (actCoord g a))
  rw [eval_rep, eval_rep, scale_shift]
  rfl

/-- Equivariance on the normalization follows by clearing a denominator in the
original coordinate ring. No evaluation of a rational function at a pole is used. -/
theorem shift_norm (g : GL (Fin n) ℂ) (z : Norm n) :
    MvPolynomial.aeval (shift g) (normEmbed n z) = normEmbed n (rho n g z) := by
  obtain ⟨a,b,hb,he⟩ := clear_norm z
  have hne : embed n (actCoord g b) ≠ 0 :=
    (map_ne_zero_iff _ Chart.injective).mpr
      ((map_ne_zero_iff _ (actCoord g).injective).mpr hb)
  apply mul_right_cancel₀ hne
  calc
    _ = MvPolynomial.aeval (shift g) (normEmbed n (z * algebraMap (Coord n) (Norm n) b)) := by
      rw [map_mul, normEmbed_base, map_mul, shift_base]
    _ = normEmbed n (rho n g (z * algebraMap (Coord n) (Norm n) b)) := by
      rw [he, normEmbed_base, shift_base, rho_base, normEmbed_base]
    _ = _ := by rw [map_mul, map_mul, rho_base, normEmbed_base]

theorem shift_rational (s : Vars n) : Cov.Rational (fun g : GL (Fin n) ℂ => shift g s) := by
  rcases s with ⟨i,j⟩ | s
  · let Z (a : Fin n) : Poly n := MvPolynomial.X (.inl (a,j))
    let F (a : Fin n) (M : Cov.Mat n ℂ) := M.adjugate i a • Z a
    have hF (a : Fin n) : Cov.Regular ℂ (F a) :=
      (Cov.Regular.adjugate i a).smul (Cov.Regular.const _)
    refine ⟨1, _, Cov.Regular.sum Finset.univ F (fun a _ => hF a), fun g => ?_⟩
    simp only [F, Z, shift, adj, Matrix.smul_apply, pow_one, Finset.smul_sum, smul_smul,
      smul_eq_mul]
  · let Z : Poly n := MvPolynomial.X (.inr s)
    let F (M : Cov.Mat n ℂ) := M.det • Z
    have hF : Cov.Regular ℂ F := Cov.Regular.determinant.smul (Cov.Regular.const Z)
    exact Cov.Rational.of_regular (F := F) hF

theorem poly_rational (P : Poly n) :
    Cov.Rational (fun g : GL (Fin n) ℂ => MvPolynomial.aeval (shift g) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact Cov.Rational.const _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P s hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hP.mul (shift_rational s)

end Chart

theorem rational_orbit (z : Norm n) : Cov.Rational (fun g => rho n g z) := by
  apply Cov.Rational.of_embed (normEmbed n).toLinearMap (normEmbed_injective n)
  change Cov.Rational (fun g => normEmbed n (rho n g z))
  simp_rw [← Chart.shift_norm]
  exact Chart.poly_rational _

private theorem fixed_center_base (g : GL (Fin n) ℂ) (c : ℂ)
    (hc : g.val = c • (1 : Cov.Mat n ℂ)) (a : Coord n) : actCoord g a = a := by
  have h (M : Cov.Mat n ℂ) : (g⁻¹).val * M * g.val = M := by
    have e : M * g.val = g.val * M := by
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    rw [mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]
  rcases a with ⟨a,ha⟩
  apply Subtype.ext
  funext p
  change a (move g p) = a p
  change a ∈ Algebra.adjoin ℂ (generators n) at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [x_move, h]
    · simp only [y_move, h]
    · rfl
    · rfl
  | algebraMap _ => rfl
  | add _ _ _ _ hp hq => rw [Pi.add_apply, Pi.add_apply, hp, hq]
  | mul _ _ _ _ hp hq => rw [Pi.mul_apply, Pi.mul_apply, hp, hq]

theorem fixed_center (n : ℕ) : Cov.CenterFixed (rho n) := by
  intro g c hc z
  apply Subtype.ext
  change actRat g z.val = z.val
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective (Coord n) z.val
  rw [← hab, map_div₀, actRat_base, actRat_base, fixed_center_base g c hc,
    fixed_center_base g c hc]

/-- The entry-spanning assertion of §1, for the normalization itself. -/
theorem entry_spanning (n : ℕ) : Cov.EntrySpanning (rho n) :=
  Cov.entrySpanning_of_rational (fixed_center n) rational_orbit

end IsoComm
