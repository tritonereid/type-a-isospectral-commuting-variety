import Proof.RowSpan

/-!
# Two-row changes and their action on the alternating part

Mix two original rows through a two by two matrix, allowing local-coordinate
polynomial entries. The remaining rows can simultaneously be scaled.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Matrix Equiv

variable {n r q d : ℕ} {u : Fin q → Fin r} {a b : Fin r} {P : PolyR n r}

structure Mix (n : ℕ) where
  aa : Fin n → Coeff n
  ab : Fin n → Coeff n
  ba : Fin n → Coeff n
  bb : Fin n → Coeff n
  scalar : Coeff n

namespace Mix

structure Admissible (M : Mix n) : Prop where
  aa : Multiplier M.aa
  ab : Multiplier M.ab
  ba : Multiplier M.ba
  bb : Multiplier M.bb

variable (M : Mix n)

def rows (a b : Fin r) : Rows n r r :=
  fun i j => if i = a then
    includeCoeff r (M.aa j) * v a j + includeCoeff r (M.ab j) * v b j
    else if i = b then
      includeCoeff r (M.ba j) * v a j + includeCoeff r (M.bb j) * v b j
    else includeCoeff r M.scalar * v i j

theorem decorated (a b : Fin r) (h : M.Admissible) (i : Fin r) :
    Decorated (M.rows a b i) := by
  unfold rows
  by_cases hi : i = a
  · simpa only [hi, ↓reduceIte] using
      (h.aa (Decorated.row a)).add (h.ab (Decorated.row b))
  by_cases hj : i = b
  · subst i
    simpa only [hi, ↓reduceIte] using
      (h.ba (Decorated.row a)).add (h.bb (Decorated.row b))
  simpa only [hi, hj, ↓reduceIte] using (Decorated.row i).coeff M.scalar

theorem double_comm (a b i : Fin r) (hai : a ≠ i) (hbi : b ≠ i) (P : PolyR n r) :
    subst (double i) (subst (M.rows a b) P) = subst (M.rows a b) (subst (double i) P) := by
  apply subst_swap
  intro k j
  by_cases h : k = i
  · subst k
    simp [double, rows, hai.symm, hbi.symm, subst_coeff, map_ofNat]
    ring
  by_cases ha : k = a
  · subst k; simp [double, rows, hai, hbi, subst_coeff]
  by_cases hb : k = b
  · subst k; simp [double, rows, ha, hai, hbi, subst_coeff]
  simp [double, rows, h, ha, hb, subst_coeff]

theorem exchange_comm (a b i k : Fin r) (hai : a ≠ i) (hbi : b ≠ i)
    (hak : a ≠ k) (hbk : b ≠ k) (P : PolyR n r) :
    subst (exchange i k) (subst (M.rows a b) P) =
      subst (M.rows a b) (subst (exchange i k) P) := by
  apply subst_swap
  intro s j
  have ha : swap i k a = a := swap_apply_of_ne_of_ne hai hak
  have hb : swap i k b = b := swap_apply_of_ne_of_ne hbi hbk
  have ha' : swap i k s = a ↔ s = a := by rw [swap_apply_eq_iff, ha]
  have hb' : swap i k s = b ↔ s = b := by rw [swap_apply_eq_iff, hb]
  by_cases h : s = a
  · subst s; simp [exchange, rows, ha, hb, subst_coeff]
  by_cases h' : s = b
  · subst s; simp [exchange, rows, ha, hb, h, subst_coeff]
  simp [exchange, rows, ha', hb', h, h', subst_coeff]

theorem form (hM : M.Admissible) (hp : Form d u P) (ha : ∀ i, u i ≠ a)
    (hb : ∀ i, u i ≠ b) : Form d u (subst (M.rows a b) P) where
  generated := decorated_generated _ (M.decorated a b hM) hp.generated
  linear i := by rw [M.double_comm _ _ _ (ha i).symm (hb i).symm, hp.linear, map_add]
  alt i j hij := by
    rw [M.exchange_comm _ _ _ _ (ha i).symm (hb i).symm (ha j).symm (hb j).symm,
      hp.alt _ _ hij, map_neg]

end Mix
def dilate (c : Coeff n) : Rows n r r :=
  fun i j => includeCoeff r c * v i j

lemma dilate_det (c : Coeff n) (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    subst (dilate c) (detTerm rows a b) = includeCoeff r c ^ n * detTerm rows a b := by
  let M : Matrix (Fin n) (Fin n) (PolyR n r) :=
    Matrix.of fun i j => v (rows i) j * x j ^ a i * y j ^ b i
  have he : (subst (dilate c)).mapMatrix M =
      Matrix.of (fun i j => includeCoeff r c * M i j) := by
    ext i j
    simp [M, dilate, mul_assoc]
  change subst (dilate c) M.det = _ * M.det
  rw [AlgHom.map_det, he, Matrix.det_mul_column (fun _ => includeCoeff r c)]
  simp

lemma dilate_generated (c : Coeff n) (h : Generated d P) :
    subst (dilate c) P = includeCoeff r c ^ (n*d) * P := by
  induction h with
  | zero => rw [map_zero,mul_zero]
  | const => rw [subst, aeval_C, algebraMap_eq, Nat.mul_zero, pow_zero, one_mul]
  | add _ _ h k => rw [map_add, h, k, mul_add]
  | x i _ h => rw [map_mul, h, subst_eig, mul_assoc]
  | y i _ h => rw [map_mul, h, subst_eig, mul_assoc]
  | det rows a b _ h =>
    rw [map_mul, h, dilate_det, Nat.mul_succ, pow_add, mul_mul_mul_comm]

/-- The change with first row equal to the Koszul relation. -/
def forward (t : Coeff n) : Mix n where
  aa := first
  ab j := -second j
  ba _ := t
  bb _ := 1
  scalar := 1

/-- Its inverse after clearing the common denominator. -/
def backward (t : Coeff n) (W : Fin n → Coeff n) : Mix n where
  aa := W
  ab j := W j * second j
  ba j := W j * (-t)
  bb j := W j * first j
  scalar := denominator t

lemma forward_admissible (t : Coeff n) : (forward t).Admissible := by
  refine ⟨mult_first n,?_, Multiplier.const _, Multiplier.const _⟩
  have h := (Multiplier.const (0 : Coeff n)).sub (mult_second n)
  simpa only [zero_sub] using! h

lemma backward_admissible (t : Coeff n) {W : Fin n → Coeff n} (hw : Multiplier W) :
    (backward t W).Admissible :=
  ⟨hw,hw.mul (mult_second n),hw.mul (Multiplier.const _),hw.mul (mult_first n)⟩

lemma cofactor_eq (r : ℕ) (t : Coeff n) {W : Fin n → Coeff n}
    (he : ∀ j, line t j * W j = denominator t) (j : Fin n) :
    (x j + includeCoeff r t * y j) * includeCoeff r (W j) = includeCoeff r (denominator t) := by
  simpa only [line, map_add, map_mul, include_first, include_second] using
    congrArg (includeCoeff r) (he j)

lemma forward_backward (t : Coeff n) {W : Fin n → Coeff n}
    (he : ∀ j, line t j * W j = denominator t) (hab : a ≠ b) (P : PolyR n r) :
    subst ((forward t).rows a b) (subst ((backward t W).rows a b) P) =
      subst (dilate (denominator t)) P := by
  have hs : (subst ((forward t).rows a b)).comp (subst ((backward t W).rows a b)) =
      subst (dilate (denominator t)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change subst ((forward t).rows a b) (subst ((backward t W).rows a b) (v i j)) =
        subst (dilate (denominator t)) (v i j)
      rw [subst_v, subst_v]
      by_cases hi : i = a
      · subst i
        simp [Mix.rows, backward, forward, dilate, subst_coeff, hab.symm]
        rw [← cofactor_eq r t he j]
        ring
      by_cases hj : i = b
      · subst i
        simp [Mix.rows, backward, forward, dilate, subst_coeff, hab.symm]
        rw [← cofactor_eq r t he j]
        ring
      simp [Mix.rows, backward, forward, dilate, subst_coeff, hi, hj]
    · rw [AlgHom.comp_apply, subst_eig, subst_eig, subst_eig]
  exact DFunLike.congr_fun hs P

/-- The forward change takes ordinary insertion to relation insertion. -/
lemma forward_close (t : Coeff n) (a b : Fin r) (P : PolyR n (r+1)) :
    subst (relation a b) (subst ((forward t).rows a.castSucc b.castSucc) P) =
      subst ((forward t).rows a b) (subst (close a) P) := by
  apply subst_swap
  intro i j
  cases i using Fin.lastCases with
  | last =>
    simp [Mix.rows, forward, Ne.symm (Fin.castSucc_ne_last a), Ne.symm (Fin.castSucc_ne_last b)]
    ring
  | cast i =>
    by_cases hi : i = a
    · subst i; simp [Mix.rows, forward]
    by_cases hj : i = b
    · subst i; simp [Mix.rows, forward, hi, subst_coeff]
    simp [Mix.rows, forward, hi, hj]

/-- In the reverse direction, clear all the denominators at once. -/
lemma backward_relation (t : Coeff n) {W : Fin n → Coeff n}
    (he : ∀ j, line t j * W j = denominator t) (hab : a ≠ b) (P : PolyR n (r+1)) :
    subst ((backward t W).rows a b) (subst (relation a b) P) =
      subst (close a) (subst ((backward t W).rows a.castSucc b.castSucc) P) := by
  apply subst_swap
  intro i j
  cases i using Fin.lastCases with
  | last =>
    simp [Mix.rows, backward, hab.symm, subst_coeff, Ne.symm (Fin.castSucc_ne_last a),
      Ne.symm (Fin.castSucc_ne_last b)]
    rw [← cofactor_eq r t he j]
    ring
  | cast i =>
    by_cases hi : i = a
    · subst i; simp [Mix.rows, backward, subst_coeff]
    by_cases hj : i = b
    · subst i; simp [Mix.rows, backward, hi, subst_coeff]
    simp [Mix.rows, backward, hi, hj, subst_coeff]

end IsoComm.Chart.Row
