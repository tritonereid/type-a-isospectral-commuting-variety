import Proof.V23Pure
import Proof.V23SymHom
import Mathlib.Algebra.Module.TransferInstance

/-! # The statement of Section 1 on tensor powers and symmetric powers -/

noncomputable section
namespace IsoComm.V23.Tensors
open V19 Cov V19.Evaluation Coloring Chart.Row
open V19.Polygraph
open scoped TensorProduct
attribute [local instance] V19.normAlg V19.normMod normGroup normMonoid
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 195000
variable {n m : ℕ}

theorem entries_span (n : ℕ) :
    Submodule.span ℂ {x : Norm n | ∃ (m : ℕ) (f : TensorHom n m) (r s : Word n m),
      components n m (Norm n) (f.val (words n m s)) r = x} = ⊤ := by
  rw [← entries_eq (rho n)]
  exact V19.lemma13 n

/-- The inverse in Proposition 1.4 on pure powers in the actual symmetric
power. The equality below is in the output word coordinates, with
coefficients in the normalization. -/
theorem polygraph_inverse (H : Fin m → Plane) (v : Standard n) (r : Word n m) :
    components n m (Norm n)
      (((polygraph n m).symm (Ideal.Quotient.mk _ (slots n H))).val (constantPower m v)) r =
    ∏ j, (xy n (H j)).mulVec (fun i => algebraMap ℂ (Norm n) (v i)) (r j) := by
  rw [on_power]
  let T := (symmetricPolygraph n m).symm (Ideal.Quotient.mk _ (slots n H))
  have he : encode (((polygraph n m).symm (Ideal.Quotient.mk _ (slots n H))).val.comp
      (projection n m)) = T.val.val :=
    congrArg (fun y : SymSource n m => y.val.val) ((symMatrix n m).apply_symm_apply T)
  rw [he]
  exact symmetricPolygraph_inverse _ _ _

scoped instance eigenModule (n m : ℕ) : Module (Coeff n) (TensorHom n m) :=
  (coefficients n m).toAddEquiv.module _

scoped instance polynomialModule (n m : ℕ) : Module (TestPoly n m) (TensorHom n m) :=
  (coefficients n m).toAddEquiv.module _


scoped instance asGroup (n m : ℕ) : AddCommGroup (TensorHom n m) :=
  Module.addCommMonoidToAddCommGroup ℂ

def overEigen (n m : ℕ) : TensorHom n m ≃ₗ[Coeff n] cov n m :=
  (coefficients n m).toAddEquiv.linearEquiv (Coeff n)

def overPlane (n m : ℕ) : TensorHom n m ≃ₗ[TestPoly n m] cov n m :=
  (coefficients n m).toAddEquiv.linearEquiv (TestPoly n m)

end IsoComm.V23.Tensors

namespace IsoComm.V23
open Tensors V19 Cov V19.Polygraph Chart.Row Coloring
attribute [local instance] V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid

/-- Proposition 1.4 for equivariant maps between actual tensor powers.
The equality of annihilators gives the reduced support scheme as well. -/
theorem proposition14 (n m : ℕ) :
    Nonempty (SymHom n m ≃ₗ[ℂ] Coordinate n m) ∧
    Module.Finite (Coeff n) (TensorHom n m) ∧
    Module.annihilator (TestPoly n m) (TensorHom n m) = ideal n m ∧
    Module.support (TestPoly n m) (TensorHom n m) = PrimeSpectrum.zeroLocus (ideal n m) := by
  have hf : Module.Finite (TestPoly n m) (TensorHom n m) :=
    Module.Finite.equiv (overPlane n m).symm
  have ha : Module.annihilator (TestPoly n m) (TensorHom n m) = ideal n m :=
    (overPlane n m).annihilator_eq.trans (Polygraph.annihilator n m)
  refine ⟨⟨Tensors.polygraph n m⟩, Module.Finite.equiv (overEigen n m).symm, ha, ?_⟩
  rw [Module.support_eq_zeroLocus,ha]

end IsoComm.V23
