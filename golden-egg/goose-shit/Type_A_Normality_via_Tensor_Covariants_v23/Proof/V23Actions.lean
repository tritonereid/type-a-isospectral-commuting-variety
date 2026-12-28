import Proof.V23Covariants

/-! # Polynomial actions on actual tensor intertwiners -/

noncomputable section
namespace IsoComm.V23.Tensors
open V19 Cov V19.Evaluation Coloring Chart.Row V19.Polygraph
open scoped TensorProduct
attribute [local instance] V19.normAlg V19.normMod normGroup normMonoid
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 130000
variable {n m : ℕ}

scoped instance (priority := high) smul_eigen (n m : ℕ) : SMul (Coeff n) (TensorHom n m) :=
  (eigenModule n m).toSMul

scoped instance (priority := high) smul_plane (n m : ℕ) : SMul (TestPoly n m) (TensorHom n m) :=
  (polynomialModule n m).toSMul

lemma sc_eigen (p : Coeff n) (f : TensorHom n m) :
    coefficients n m (p • f) = p • coefficients n m f :=
  (overEigen n m).map_smul p f

lemma sc_plane (p : TestPoly n m) (f : TensorHom n m) :
    coefficients n m (p • f) = p • coefficients n m f :=
  (overPlane n m).map_smul p f

theorem eigen_action (p : Coeff n) (f : TensorHom n m) :
    (MvPolynomial.rename Sum.inl p : TestPoly n m) • f = p • f := by
  apply (coefficients n m).injective
  rw [sc_plane,sc_eigen,eigen_smul]

lemma read_diag (f : TensorHom n m) :
    V19.diag n m (matrixModel (rho n) m f) = (coefficients n m f).val := rfl

theorem slot_action (H : Fin m → Plane) (f : TensorHom n m) :
    encode ((slots n H) • f).val = (operator n H).val * encode f.val := by
  have he : matrixModel (rho n) m ((slots n H) • f) =
      Evaluation.compose (operator n H) (matrixModel (rho n) m f) := by
    apply V19.diag_injective n m
    rw [operator_out,read_diag,read_diag,sc_plane]
    rfl
  exact congrArg (fun T : Diag.TensorCov n m => T.val) he

theorem eigen_matrix (p : Coeff n) (f : TensorHom n m) :
    ∀ r s, encode (p • f).val r s = eigenMap n p * encode f.val r s := by
  have he : matrixModel (rho n) m (p • f) =
      times _ (eigen_fixed p) (matrixModel (rho n) m f) := by
    apply V19.diag_injective n m
    rw [diag_times,read_diag,read_diag,sc_eigen]
    rfl
  exact fun r s => congrArg (fun T : Diag.TensorCov n m => T.val r s) he

end IsoComm.V23.Tensors
