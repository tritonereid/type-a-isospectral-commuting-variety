import Proof.V19CxTwisted
import Proof.V19DepthProduct

/-!
# Polynomial linearity of the exterior tensor identifications
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


scoped instance polynomialComm (S : Finset (Fin (count n m))) :
    SMulCommClass (base n m S) (R n m) (U S) where
  smul_comm b r x := by
    rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
    exact mul_left_comm _ _ _

def plainTensor (hS : S.Nonempty) (J : Finset (Fin n)) :
    Plain S J ≃ₗ[R n m] sections S J :=
  ((pullTensor hS J).restrictScalars (R n m)).trans (sectionsEquiv J)

lemma twisted_smul (hS : S.Nonempty) (J : Finset (Fin n)) (r : R n m) (w : Twisted S J) :
    twistedEquiv hS J (r • w) = r • twistedEquiv hS J w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,twisted_add,hx,hy,twisted_add,smul_add]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [tmul_add,smul_add,twisted_add,ha,hb,twisted_add,smul_add]
    | tmul f y =>
      rw [smul_tmul']
      apply operators_ext
      intro p
      let z := onChart S p
      change applyOp _ z.val = moment z.val (r • (twistedEquiv hS J _).val)
      rw [map_smul (moment z.val),moment_apply,twisted_apply,twisted_apply]
      change _ * (r • x.val * _) = _
      rw [Algebra.smul_def,Algebra.smul_def]
      ring

def twistTensor (hS : S.Nonempty) (J : Finset (Fin n)) :
    Twisted S J ≃ₗ[R n m] operators S J where
  toEquiv := twistedEquiv hS J
  map_add' := twisted_add hS J
  map_smul' := twisted_smul hS J

end IsoComm.V19.Hilb.External

