import Proof.V19CovTensor
import Proof.V19CovEval

/-!
# Output and input polynomial actions

On a tensor product of matrices hⱼ(x,y), restriction is diagonal with
the product of the evaluations hⱼ(zᵣⱼ). This explicitly intertwines the two
compositions on the normalization with the row and column multipliers.
-/

noncomputable section
namespace IsoComm.V19.Evaluation
open Matrix Cov Diag Equiv MvPolynomial Chart.Row Coloring FFT
variable {n m : ℕ}
attribute [local instance] IsoComm.V19.FFT.normAlg IsoComm.V19.FFT.normMod

def slots (n : ℕ) (H : Fin m → Plane) : TestPoly n m := ∏ j, slot j (H j)

lemma pull_slots (r : Word n m) (H : Fin m → Plane) :
    pull r (slots n H) = ∏ j, label (r j) (H j) := by simp [slots,map_prod]

def operator (n : ℕ) (H : Fin m → Plane) : TensorCov n m :=
  ⟨tensor (fun i => xy n (H i)),tensor_equivariant fun i => xy_equivariant n (H i)⟩

lemma operator_pure (H : Fin m → Plane) (v : Fin n → Norm n) (r : Word n m) :
    onPure (operator n H).val v r = ∏ i, (xy n (H i)).mulVec v (r i) :=
  onPure_tensor _ _ _

lemma operator_diag (n : ℕ) (H : Fin m → Plane) :
    (restrictEntry n).mapMatrix (operator n H).val =
      Matrix.diagonal (fun r => pull r (slots n H)) := by
  refine Matrix.ext fun r s => ?_
  change restrictEntry n (∏ i, xy n (H i) (r i) (s i)) = _
  rw [map_prod]
  have e (i : Fin m) : restrictEntry n (xy n (H i) (r i) (s i)) =
      Matrix.diagonal (fun j => label j (H i)) (r i) (s i) :=
    congrFun (congrFun (xy_restrict n (H i)) (r i)) (s i)
  simp only [e]
  by_cases h : r = s
  · subst s
    simp only [Matrix.diagonal_apply_eq,pull_slots]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

lemma diag_apply (T : TensorCov n m) (r s : Word n m) :
    V19.diag n m T r s = (restrictEntry n).mapMatrix T.val r s := by
  rw [← table_diag]; rfl

lemma operator_graph (n : ℕ) (H : Fin m → Plane) :
    V19.diag n m (operator n H) = graph 1 (slots n H) := by
  funext r s
  rw [diag_apply,operator_diag,graph]
  by_cases h : r = s
  · simp [h]
  · simp [h,Ne.symm h]

lemma operator_out (H : Fin m → Plane) (T : TensorCov n m) :
    V19.diag n m (compose (operator n H) T) = pAct (slots n H) (V19.diag n m T) := by
  funext r s
  rw [diag_apply,pAct,diag_apply]
  change (restrictEntry n).mapMatrix ((operator n H).val * T.val) r s = _
  rw [map_mul,operator_diag,Matrix.diagonal_mul]

lemma operator_in (H : Fin m → Plane) (T : TensorCov n m) :
    V19.diag n m (compose T (operator n H)) = qAct (slots n H) (V19.diag n m T) := by
  funext r s
  rw [diag_apply,qAct,diag_apply]
  change (restrictEntry n).mapMatrix (T.val * (operator n H).val) r s = _
  rw [map_mul,operator_diag,Matrix.mul_diagonal,mul_comm]

end IsoComm.V19.Evaluation
