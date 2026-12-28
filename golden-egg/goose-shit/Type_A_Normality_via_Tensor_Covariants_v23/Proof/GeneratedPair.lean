import Proof.WordPair
import Proof.DetCriterion

/-!
# Degree and collision equations for decorated determinants

Each determinant has weight one at every column and vanishes on a
collision. Products of d determinants therefore satisfy the arc condition
of order d.
-/

noncomputable section
open MvPolynomial Matrix
namespace IsoComm.Chart
variable {n r d : ℕ} {P : PolyR n r}

theorem detTerm_columnWeight (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    IsWeightedHomogeneous (columnWeight n r) (detTerm rows a b) (fun _ => 1) := by
  rw [detTerm, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  have hz : IsWeightedHomogeneous (columnWeight n r) ((σ.sign : ℤ) : PolyR n r) 0 := by
    simpa using isWeightedHomogeneous_C (columnWeight n r) ((σ.sign : ℤ) : ℂ)
  have h (i : Fin n) :
      IsWeightedHomogeneous (columnWeight n r)
        ((X (.inl (rows (σ i),i)) : PolyR n r) * X (.inr (.inl i)) ^ a (σ i) *
          X (.inr (.inr i)) ^ b (σ i)) (Pi.single i 1) := by
    simpa only [columnWeight,smul_zero,add_zero] using
      ((isWeightedHomogeneous_X ℂ (columnWeight n r) (.inl (rows (σ i),i))).mul
        ((isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inl i))).pow (a (σ i)))).mul
        ((isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inr i))).pow (b (σ i)))
  have he := hz.mul (IsWeightedHomogeneous.prod Finset.univ _ _ (fun i _ => h i))
  rw [zero_add,show (∑ i : Fin n, Pi.single i (1 : ℕ)) = fun _ => 1 from by
    funext k; simp [Finset.sum_apply,Pi.single_apply]] at he
  exact he

theorem detTerm_pair (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    PairDivisible 1 (detTerm rows a b) := by
  apply (Word.pair_iff_collapse (detTerm_columnWeight rows a b)).mpr
  intro i j hij
  rw [detTerm,AlgHom.map_det]
  apply Matrix.det_zero_of_column_eq hij
  intro k
  simp [AlgHom.mapMatrix_apply,Word.collapse,CRT.merge,hij]

theorem Generated.weight (h : Generated d P) :
    IsWeightedHomogeneous (columnWeight n r) P (fun _ => d) := by
  induction h with
  | zero => exact isWeightedHomogeneous_zero ℂ _ _
  | const => exact isWeightedHomogeneous_C _ _
  | add _ _ h k => exact h.add k
  | x i _ h =>
    simpa [columnWeight] using h.mul (isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inl i)))
  | y i _ h =>
    simpa [columnWeight] using h.mul (isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inr i)))
  | det rows a b _ h => exact h.mul (detTerm_columnWeight rows a b)

theorem Generated.pair (h : Generated d P) : PairDivisible d P := by
  induction h with
  | zero => intro i j hij g a b c u v; simp [pairPolynomial]
  | const => intro i j hij g a b c u v; simp
  | add _ _ h k =>
    intro i j hij g a b c u v
    rw [pairPolynomial,map_add]
    exact dvd_add (h i j hij g a b c u v) (k i j hij g a b c u v)
  | x _ _ h | y _ _ h =>
    intro i j hij g a b c u v
    rw [pairPolynomial,map_mul]
    exact dvd_mul_of_dvd_left (h i j hij g a b c u v) _
  | det rows x y _ h =>
    intro i j hij g a b c u v
    rw [pow_add,pairPolynomial,map_mul]
    exact mul_dvd_mul (h i j hij g a b c u v) (detTerm_pair rows x y i j hij g a b c u v)

end IsoComm.Chart
