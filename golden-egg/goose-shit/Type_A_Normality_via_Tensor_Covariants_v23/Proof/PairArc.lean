import Proof.Arc

/-!
# A controlled collision of two eigenvectors and ordered points

Replace column `j` by `c gᵢ + t gⱼ` and the point `j` by `zᵢ + t(u,v)`.
Conjugation turns this singular basis change into a regular triangular pair.
-/

noncomputable section
open Matrix
namespace IsoComm.Arc.Pair
variable {n : ℕ} (i j : Fin n)

def weights (t : ℂ) (k : Fin n) : ℂ := if j = k then t else 1

def changeBasis (c t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (weights j t) * Matrix.transvection i j c

theorem det_change (h : i ≠ j) (c t : ℂ) : (changeBasis i j c t).det = t := by
  rw [changeBasis, det_mul, det_transvection_of_ne _ _ h, mul_one, det_diagonal]
  simp [weights]

def basis (h : i ≠ j) (c : ℂ) (t : ℂˣ) : GL (Fin n) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (changeBasis i j c t.val)
    (by rw [det_change i j h]; exact t.ne_zero)

theorem basis_val (h : i ≠ j) (c : ℂ) (t : ℂˣ) :
    (basis i j h c t).val = changeBasis i j c t.val := rfl

theorem column (h : i ≠ j) (g : GL (Fin n) ℂ) (c : ℂ) (t : ℂˣ) (r k : Fin n) :
    (g * basis i j h c t).val r k =
      if k = j then c * g.val r i + t.val * g.val r j else g.val r k := by
  rw [Units.val_mul, basis_val, changeBasis, ← mul_assoc]
  by_cases hk : k = j
  · subst k
    rw [mul_transvection_apply_same, mul_diagonal, mul_diagonal]
    simp [weights, h.symm, add_comm, mul_comm]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hk, mul_diagonal]
    simp [weights,hk,Ne.symm hk]

def points (a : Fin n → ℂ) (u t : ℂ) (k : Fin n) : ℂ :=
  if k = j then a i + t * u else a k

def path (h : i ≠ j) (g : GL (Fin n) ℂ) (a b : Fin n → ℂ) (c u v : ℂ)
    (t : ℂˣ) : Param n :=
  (g * basis i j h c t, points i j a u t.val, points i j b v t.val)

theorem path_det (h : i ≠ j) (g : GL (Fin n) ℂ) (a b : Fin n → ℂ)
    (c u v : ℂ) (t : ℂˣ) :
    (path i j h g a b c u v t).1.val.det = g.val.det * t.val := by
  simp only [path, Units.val_mul, det_mul, basis_val, det_change i j h]

private theorem diag_single (d : Fin n → ℂ) (x : ℂ) :
    Matrix.diagonal d * Matrix.single i j x = Matrix.single i j (d i * x) := by
  ext k l
  rw [diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split
  · next h => rw [h.1]
  · rw [mul_zero]

private theorem single_diag (d : Fin n → ℂ) (x : ℂ) :
    Matrix.single i j x * Matrix.diagonal d = Matrix.single i j (x * d j) := by
  ext k l
  rw [mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split
  · next h => rw [h.2]
  · rw [zero_mul]

theorem triangular (h : i ≠ j) (a : Fin n → ℂ) (c u t : ℂ) :
    changeBasis i j c t * Matrix.diagonal (points i j a u t) =
      (Matrix.diagonal (points i j a u t) + Matrix.single i j (c*u)) *
        changeBasis i j c t := by
  have he : changeBasis i j c t =
      Matrix.diagonal (weights j t) + Matrix.single i j c := by
    rw [changeBasis, transvection, mul_add, mul_one, diag_single]
    simp [weights, h.symm]
  rw [he, add_mul, diagonal_mul_diagonal, single_diag, add_mul, mul_add, mul_add,
    diagonal_mul_diagonal, diag_single, single_diag, single_mul_single_of_ne _ _ _ _ h.symm,
    add_zero, add_assoc, ← Matrix.single_add]
  congr 1
  · congr 1
    funext k
    exact mul_comm _ _
  · congr 1
    simp [points, weights, h, mul_add, mul_comm, mul_left_comm]

theorem conjugate (h : i ≠ j) (g : GL (Fin n) ℂ) (a : Fin n → ℂ)
    (c u : ℂ) (t : ℂˣ) :
    (g * basis i j h c t).val * Matrix.diagonal (points i j a u t.val) *
        ((g * basis i j h c t)⁻¹).val =
      g.val * (Matrix.diagonal (points i j a u t.val) + Matrix.single i j (c*u)) *
        (g⁻¹).val := by
  have he : (basis i j h c t).val * Matrix.diagonal (points i j a u t.val) =
      (Matrix.diagonal (points i j a u t.val) + Matrix.single i j (c*u)) *
        (basis i j h c t).val := triangular i j h a c u t.val
  rw [Units.val_mul, mul_assoc g.val, he, _root_.mul_inv_rev, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]

theorem points_poly (a : Fin n → ℂ) (u : ℂ) (k : Fin n) :
    PolynomialOn (fun t => points i j a u t.val k) := by
  by_cases hk : k = j
  · simp only [points, ite_eq_left hk]
    exact (PolynomialOn.const _).add (PolynomialOn.variable_t.mul (.const _))
  · simp only [points, ite_eq_right hk]
    exact PolynomialOn.const _

private theorem polynomial_product
    {M N : ℂˣ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ r s, PolynomialOn (fun t => M t r s))
    (hN : ∀ r s, PolynomialOn (fun t => N t r s)) (r s : Fin n) :
    PolynomialOn (fun t => (M t * N t) r s) := by
  simp only [Matrix.mul_apply]
  exact PolynomialOn.sum _ (fun k t => M t r k * N t k s)
    (fun k => (hM r k).mul (hN k s))

theorem conjugate_poly (h : i ≠ j) (g : GL (Fin n) ℂ) (a : Fin n → ℂ)
    (c u : ℂ) (r s : Fin n) :
    PolynomialOn (fun t => ((g * basis i j h c t).val *
      Matrix.diagonal (points i j a u t.val) * ((g * basis i j h c t)⁻¹).val) r s) := by
  simp_rw [conjugate i j h]
  let M (t : ℂˣ) := Matrix.diagonal (points i j a u t.val) + Matrix.single i j (c*u)
  refine polynomial_product (M := fun t => g.val * M t) (N := fun _ => (g⁻¹).val)
    (polynomial_product (M := fun _ => g.val) (N := M)
      (fun _ _ => PolynomialOn.const _) ?_) (fun _ _ => PolynomialOn.const _) r s
  intro k l
  unfold M
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hk : k = l
  · simp only [ite_eq_left hk]
    exact (points_poly i j a u _).add (.const _)
  · simp only [ite_eq_right hk]
    exact PolynomialOn.const _

/-- Every coordinate function extends polynomially over the collision. -/
theorem path_poly (h : i ≠ j) (g : GL (Fin n) ℂ) (a b : Fin n → ℂ)
    (c u v : ℂ) (f : Coord n) :
    PolynomialOn (fun t => f.val (path i j h g a b c u v t)) := by
  rcases f with ⟨f,hf⟩
  change PolynomialOn (fun t => f (path i j h g a b c u v t))
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨r,s,rfl⟩ | ⟨r,s,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact conjugate_poly i j h g a c u r s
    · exact conjugate_poly i j h g b c v r s
    · exact points_poly i j a u k
    · exact points_poly i j b v k
  | algebraMap r => exact PolynomialOn.const r
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

end IsoComm.Arc.Pair
