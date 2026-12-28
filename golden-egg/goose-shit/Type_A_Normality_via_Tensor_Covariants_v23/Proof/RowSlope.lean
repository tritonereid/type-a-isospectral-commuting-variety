import Proof.Quadrature
import Proof.RowSupport

/-!
# Directional derivatives for polynomial paths in rows
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {σ A : Type*} [CommRing A] [Algebra ℂ A]

/-- Affine polynomial path in the variables. -/
def ray (B D : σ → A) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial A :=
  aeval (fun i => Polynomial.C (B i) + Polynomial.X * Polynomial.C (D i))

def slope (B D : σ → A) (P : MvPolynomial σ ℂ) : A := (ray B D P).coeff 1

theorem eval_ray (B D : σ → A) (P : MvPolynomial σ ℂ) (t : A) :
    (ray B D P).eval t = aeval (fun i => B i + t * D i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [ray, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C, aeval_C]
  | add _ _ hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X P i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, ray, aeval_X, aeval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]

theorem zero_ray (B D : σ → A) (P : MvPolynomial σ ℂ) :
    (ray B D P).coeff 0 = aeval B P := by
  simp [Polynomial.coeff_zero_eq_eval_zero, eval_ray]

@[simp] theorem slope_C (B D : σ → A) (c : ℂ) : slope B D (C c) = 0 := by
  rw [slope, ray, aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
  simp

@[simp] theorem slope_add (B D : σ → A) (P Q : MvPolynomial σ ℂ) :
    slope B D (P+Q) = slope B D P + slope B D Q := by
  simp only [slope, map_add, Polynomial.coeff_add]

theorem slope_mul_X (B D : σ → A) (P : MvPolynomial σ ℂ) (i : σ) :
    slope B D (P * X i) = slope B D P * B i + aeval B P * D i := by
  have hx : ray B D (X i) = Polynomial.C (B i) + Polynomial.X * Polynomial.C (D i) :=
    aeval_X _ _
  rw [slope, map_mul, hx, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X _ 0, zero_ray]
  rfl

theorem slope_add_direction (B D E : σ → A) (P : MvPolynomial σ ℂ) :
    slope B (D + E) P = slope B D P + slope B E P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => simp only [slope_add, hp, hq]; abel
  | mul_X P i hp =>
    rw [slope_mul_X, slope_mul_X, slope_mul_X, hp, Pi.add_apply]
    ring

theorem slope_smul_direction (B D : σ → A) (t : A) (P : MvPolynomial σ ℂ) :
    slope B (t • D) P = t * slope B D P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => simp only [slope_add, hp, hq, mul_add]
  | mul_X P i hp =>
    rw [slope_mul_X, slope_mul_X, hp, Pi.smul_apply, smul_eq_mul]
    ring

theorem slope_sub_direction (B D E : σ → A) (P : MvPolynomial σ ℂ) :
    slope B (D-E) P = slope B D P - slope B E P := by
  have he : D-E = D + (-1 : A) • E := by rw [neg_smul, one_smul, sub_eq_add_neg]
  rw [he, slope_add_direction, slope_smul_direction, neg_one_mul, sub_eq_add_neg]

theorem slope_sum_direction {ι : Type*} (B : σ → A) (D : ι → σ → A) (s : Finset ι)
    (P : MvPolynomial σ ℂ) :
    slope B (∑ i ∈ s, D i) P = ∑ i ∈ s, slope B (D i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he := slope_smul_direction B (0 : σ → A) 0 P
    simpa only [Finset.sum_empty, zero_smul, zero_mul] using he
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, slope_add_direction, ih]

theorem ray_derivative (B D : σ → A) (P : MvPolynomial σ ℂ) (t : A) :
    ((ray B D P).derivative).eval t = slope (fun i => B i + t * D i) D P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [ray, aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C,
      Polynomial.eval_zero, slope_C]
  | add _ _ hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, hp, hq, slope_add]
  | mul_X P i hp =>
    have hx : ray B D (X i) = Polynomial.C (B i) + Polynomial.X * Polynomial.C (D i) :=
      aeval_X _ _
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_ray, hx, slope_mul_X]
    simp [eval_ray]

variable {n r s : ℕ}

def base (F : Rows n r s) : VarsR n r → PolyR n s :=
  Sum.elim (Function.uncurry F) (fun t => X (.inr t))

def direction (F : Rows n r s) : VarsR n r → PolyR n s :=
  Sum.elim (Function.uncurry F) 0

def oneRow (i : Fin r) (Z : Fin n → PolyR n s) : VarsR n r → PolyR n s :=
  direction (fun k j => if k = i then Z j else 0)

theorem slope_row (F : Rows n r s) (a : Fin r) (Z : Fin n → PolyR n s) (P : PolyR n r) :
    slope (base F) (oneRow a Z) P = (aeval (path a F Z) P).coeff 1 := by
  have he : ray (base F) (oneRow a Z) = aeval (path a F Z) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · by_cases h : i = a <;> simp [ray, base, path, direction, oneRow, h]
    · simp [ray, base, path, direction, oneRow]
  rw [slope, he]

theorem slope_linear_row (F : Rows n r s) (a : Fin r) (Z : Fin n → PolyR n s)
    (P : PolyR n r) (hl : subst (double a) P = P+P) :
    slope (base F) (oneRow a Z) P =
      subst (fun k j => if k = a then Z j else F k j) P := by
  let G (k : Fin r) (j : Fin n) := if k = a then Z j else F k j
  have h : ray (base F) (oneRow a Z) P =
      ray (base F) 0 P + Polynomial.X * ray (base G) 0 P := by
    unfold ray
    apply eval_row_linear _ _ hl
    · intro j; simp [oneRow, direction, base, G]
    · rintro (⟨k,j⟩|t) hk
      · have hka : k ≠ a := fun e => hk j (by rw [e])
        simp [oneRow, direction, base, G, hka]
      · simp [oneRow,direction,base]
  have h0 : slope (base F) 0 P = 0 := by
    simpa using slope_smul_direction (base F) 0 0 P
  rw [slope, h, Polynomial.coeff_add, Polynomial.coeff_X_mul _ 0, zero_ray,
    show (ray (base F) 0 P).coeff 1 = 0 from h0, zero_add]
  rfl

lemma ray_eigen (F G : Rows n r s) (t : Fin n ⊕ Fin n) :
    ray (base F) (direction G) (X (.inr t)) = Polynomial.C (X (.inr t)) := by
  simp [ray, base, direction]

lemma ray_var_degree (F G : Rows n r s) (i : Fin r) (j : Fin n) :
    (ray (base F) (direction G) (v i j)).natDegree ≤ 1 := by
  rw [ray, v, aeval_X]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_mul_le.trans ?_))
  · simp
  · simp

lemma ray_det_degree (F G : Rows n r s) (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    (ray (base F) (direction G) (detTerm rows a b)).natDegree ≤ n := by
  rw [detTerm, AlgHom.map_det, Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine Polynomial.natDegree_mul_le.trans ?_
  have hσ : (((σ.sign : ℤ) : Polynomial (PolyR n s))).natDegree = 0 := by
    rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
  rw [hσ, zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
        ray_eigen]
      rw [← Polynomial.C_pow, ← Polynomial.C_pow]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact ray_var_degree _ _ _ _
    _ = n := by simp

theorem ray_degree (F G : Rows n r s) {d : ℕ} {P : PolyR n r} (hp : Generated d P) :
    (ray (base F) (direction G) P).natDegree ≤ n*d := by
  induction hp with
  | zero => simp
  | const c => rw [ray, aeval_C, Polynomial.algebraMap_apply, Polynomial.natDegree_C]; simp
  | add _ _ hp hq =>
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  | x i _ hp | y i _ hp =>
    rw [map_mul, ray_eigen]
    apply Polynomial.natDegree_mul_le.trans
    rwa [Polynomial.natDegree_C, add_zero]
  | det rows a b _ hp =>
    rw [map_mul, Nat.mul_succ]
    exact Polynomial.natDegree_mul_le.trans (add_le_add hp (ray_det_degree _ _ _ _ _))

end IsoComm.Chart.Row
