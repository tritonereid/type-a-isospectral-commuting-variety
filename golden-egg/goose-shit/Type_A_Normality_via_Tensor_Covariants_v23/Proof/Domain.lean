import Proof.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
The simultaneous conjugation chart has a polynomial reparametrization:
multiply both lists of eigenvalues by det(g).  This clears the only
denominator in the inverse matrix and still hits every point of the chart.
-/

noncomputable section
open Matrix
namespace IsoComm

abbrev Vars (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Vars n) ℂ

variable {n : ℕ}

def sample (p : Param n) : Vars n → ℂ
  | .inl (i,j) => p.1.val i j
  | .inr (.inl i) => p.2.1 i
  | .inr (.inr i) => p.2.2 i

def scaleParam (p : Param n) : Param n :=
  (p.1, p.1.val.det • p.2.1, p.1.val.det • p.2.2)

lemma det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 :=
  (GeneralLinearGroup.det g).ne_zero

lemma scale_surj : Function.Surjective (scaleParam (n := n)) := by
  rintro ⟨g,a,b⟩
  exact ⟨(g,g.val.det⁻¹ • a,g.val.det⁻¹ • b), by simp [scaleParam, smul_inv_smul₀ (det_ne g)]⟩

namespace Chart

def G (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) :=
  Matrix.of fun i j => MvPolynomial.X (.inl (i,j))

lemma eval_G (z : Vars n → ℂ) :
    (MvPolynomial.eval z).mapMatrix (G n) =
      Matrix.of (fun i j : Fin n => z (.inl (i,j))) := by
  ext i j
  simp [G, RingHom.mapMatrix_apply]

lemma eval_G_sample (p : Param n) :
    (MvPolynomial.eval (sample p)).mapMatrix (G n) = p.1.val := by
  rw [eval_G]
  rfl

theorem ext {P Q : Poly n} (h : ∀ p : Param n,
    MvPolynomial.eval (sample p) P = MvPolynomial.eval (sample p) Q) : P = Q := by
  have hd : (G n).det ≠ 0 := by
    intro he
    have hz := congrArg (MvPolynomial.eval (sample ((1,0,0) : Param n))) he
    rw [RingHom.map_det, eval_G_sample, map_zero] at hz
    exact det_ne 1 hz
  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro z
  rw [map_mul, map_mul, RingHom.map_det, eval_G]
  by_cases he : (Matrix.of (fun i j : Fin n => z (.inl (i,j)))).det = 0
  · simp [he]
  let p : Param n := (GeneralLinearGroup.mkOfDetNeZero _ he,
    fun i => z (.inr (.inl i)), fun i => z (.inr (.inr i)))
  have hp : sample p = z := by
    funext s
    rcases s with ⟨i,j⟩ | (i | i) <;> rfl
  exact congrArg (_ * ·) (hp ▸ h p : MvPolynomial.eval z P = MvPolynomial.eval z Q)

lemma adj (g : GL (Fin n) ℂ) : g.val.adjugate = g.val.det • (g⁻¹).val := by
  calc
    _ = (g.val.adjugate * g.val) * (g⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [adjugate_mul, smul_mul_assoc, one_mul]

def weighted (a : Fin n → Poly n) := G n * Matrix.diagonal a * (G n).adjugate

lemma eval_weighted (p : Param n) (a : Fin n → Poly n) (i j : Fin n) :
    MvPolynomial.eval (sample p) (weighted a i j) =
    (p.1.val * Matrix.diagonal (p.1.val.det •
      (fun k => MvPolynomial.eval (sample p) (a k))) * (p.1⁻¹).val) i j := by
  let e := MvPolynomial.eval (sample p)
  have hdiag : e.mapMatrix (Matrix.diagonal a) = Matrix.diagonal (fun k => e (a k)) := by
    ext k l
    by_cases h : k = l <;> simp [RingHom.mapMatrix_apply, h]
  change e.mapMatrix (weighted a) i j = _
  unfold weighted
  rw [map_mul, map_mul, RingHom.map_adjugate, hdiag, show e.mapMatrix (G n) = _ from
    eval_G_sample p, adj, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.mul_smul, smul_mul_assoc]

lemma represent (f : Coord n) :
    ∃ P : Poly n, ∀ p : Param n, MvPolynomial.eval (sample p) P = f.val (scaleParam p) := by
  rcases f with ⟨f,hf⟩
  change ∃ P : Poly n, ∀ p : Param n, MvPolynomial.eval (sample p) P = f (scaleParam p)
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · refine ⟨weighted (fun k => MvPolynomial.X (.inr (.inl k))) i j, fun p => ?_⟩
      rw [eval_weighted]
      simp [x, scaleParam, sample]
    · refine ⟨weighted (fun k => MvPolynomial.X (.inr (.inr k))) i j, fun p => ?_⟩
      rw [eval_weighted]
      simp [y, scaleParam, sample]
    · refine ⟨(G n).det * MvPolynomial.X (.inr (.inl i)), fun p => ?_⟩
      rw [map_mul, RingHom.map_det, eval_G_sample, MvPolynomial.eval_X]
      rfl
    · refine ⟨(G n).det * MvPolynomial.X (.inr (.inr i)), fun p => ?_⟩
      rw [map_mul, RingHom.map_det, eval_G_sample, MvPolynomial.eval_X]
      rfl
  | algebraMap r => exact ⟨MvPolynomial.C r, fun _ => MvPolynomial.eval_C r⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    exact ⟨P + Q, fun p => by rw [map_add,hP,hQ]; rfl⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    exact ⟨P * Q, fun p => by rw [map_mul,hP,hQ]; rfl⟩

def rep (f : Coord n) := (represent f).choose

lemma eval_rep (f : Coord n) (p : Param n) :
    MvPolynomial.eval (sample p) (rep f) = f.val (scaleParam p) :=
  (represent f).choose_spec p

def embed (n : ℕ) : Coord n →ₐ[ℂ] Poly n where
  toFun := rep
  map_zero' := ext fun _ => by rw [eval_rep, map_zero]; rfl
  map_one' := ext fun _ => by rw [eval_rep, map_one]; rfl
  map_add' _ _ := ext fun _ => by rw [eval_rep, map_add, eval_rep, eval_rep]; rfl
  map_mul' _ _ := ext fun _ => by rw [eval_rep, map_mul, eval_rep, eval_rep]; rfl
  commutes' r := ext fun _ => by rw [eval_rep]; exact (MvPolynomial.eval_C r).symm

theorem injective : Function.Injective (embed n) := by
  intro f g h
  change rep f = rep g at h
  apply Subtype.ext
  funext p
  obtain ⟨p,rfl⟩ := scale_surj p
  rw [← eval_rep, ← eval_rep, h]

end Chart

instance coordDomain (n : ℕ) : IsDomain (Coord n) :=
  Function.Injective.isDomain (Chart.embed n) Chart.injective

end IsoComm
