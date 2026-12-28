import Proof.V23Top

/-! # Input actions on the last term, Remark 2.6 -/

noncomputable section
namespace IsoComm.V23.Last
open V19 V19.Cx V19.Polygraph V19.Evaluation Cov Coloring Tensors
open scoped TensorProduct Classical
attribute [local instance] V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ}

def asHom (n m : ℕ) : last n m ≃ₗ[TestPoly n m] TensorHom n m :=
  (table n m).trans (overPlane n m).symm

def matrix (x : last n m) := matrixModel (rho n) m (asHom n m x)

lemma matrix_read (x : last n m) (r s : Word n m) :
    includeZ n m (V19.diag n m (matrix x) r s) = Cx.read x (lifted r) (lifted s) := by
  have hh : V19.diag n m (matrix x) = (table n m x).val :=
    congrArg (fun z : cov n m => z.val) ((overPlane n m).apply_symm_apply (table n m x))
  rw [hh,table_read]

lemma matrix_perm (x : last n m) (σ : Orderings m) :
    matrix (actS n Finset.univ σ x) = permIn σ (matrix x) := by
  apply diag_injective n m
  rw [diag_permIn]
  funext r s
  apply lift_injective n m
  change _ = includeZ n m (V19.diag n m (matrix x) r (s ∘ σ))
  rw [matrix_read,matrix_read,read_actS (valid_lifted r)]
  rfl

lemma matrix_slots (x : last n m) (H : Fin m → Plane) :
    matrix (actQ Finset.univ (slots n H) x) =
      Evaluation.compose (matrix x) (operator n H) := by
  apply diag_injective n m
  rw [operator_in]
  funext r s
  apply lift_injective n m
  rw [matrix_read,read_actQ (valid_lifted r),restrict_all]
  change _ = includeZ n m (Coloring.pull s (slots n H) * V19.diag n m (matrix x) r s)
  rw [map_mul,matrix_read]

theorem permute_tensor (x : last n m) (σ : Orderings m) (w : Fin m → Standard n) :
    (asHom n m (actS n Finset.univ σ x)).val (⨂ₜ[ℂ] i, w i) =
      (asHom n m x).val (⨂ₜ[ℂ] i, w (σ i)) := by
  let t := PiTensorProduct.reindex ℂ (fun _ : Fin m => Standard n) σ.symm
  have he : (asHom n m (actS n Finset.univ σ x)).val =
      (asHom n m x).val.comp t.toLinearMap := by
    apply (words n m).ext
    intro s
    have hw : t (words n m s) = words n m (s ∘ σ) := by
      rw [words_apply,words_apply,PiTensorProduct.reindex_tprod]
      rfl
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hw]
    apply (components n m (Norm n)).injective
    funext r
    exact congrArg (fun T : Diag.TensorCov n m => T.val r s) (matrix_perm x σ)
  rw [he,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,PiTensorProduct.reindex_tprod]
  rfl

def wordVector {A : Type} [CommRing A] (w : Fin m → Fin n → A) (s : Word n m) : A :=
  ∏ j, w j (s j)

def evaluate (x : last n m) (w : Fin m → Fin n → Norm n) :=
  (matrix x).val.mulVec (wordVector w)

lemma onVectors {A : Type} [CommRing A] (f : Fin m → Mat n A) (v : Fin m → Fin n → A) :
    (Evaluation.tensor f).mulVec (wordVector v) =
      wordVector (fun i => (f i).mulVec (v i)) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,Evaluation.tensor,Matrix.of_apply,wordVector,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => f i (r i) k * v i k)).symm

theorem multiply_tensor (x : last n m) (H : Fin m → Plane) (w : Fin m → Fin n → Norm n) :
    evaluate (actQ Finset.univ (slots n H) x) w =
      evaluate x (fun j => (xy n (H j)).mulVec (w j)) := by
  rw [evaluate,evaluate,matrix_slots]
  change ((matrix x).val * Evaluation.tensor (fun i => xy n (H i))).mulVec (wordVector w) = _
  rw [← Matrix.mulVec_mulVec,onVectors]

end IsoComm.V23.Last
