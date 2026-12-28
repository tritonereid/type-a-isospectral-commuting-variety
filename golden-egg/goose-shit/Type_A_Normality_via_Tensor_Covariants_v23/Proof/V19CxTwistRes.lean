import Proof.V19CxTwisted

/-!
# Naturality for the twisted pullback and its operator model
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


def twistRes (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) :
    Twisted S J →ₛₗ[inclBase h] Twisted T J :=
  TensorProduct.map (orderedRes h) (TensorProduct.map (dualRes hS h) (baseTensorRes h J))

lemma twistRes_tmul (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : U S) (f : Dual S) (y : BaseTensor S J) :
    twistRes hS h J (x ⊗ₜ[base n m S] (f ⊗ₜ[base n m S] y)) =
      orderedRes h x ⊗ₜ[base n m T] (dualRes hS h f ⊗ₜ[base n m T] baseTensorRes h J y) := by
  rw [twistRes,map_tmul,map_tmul]

theorem twisted_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (w : Twisted S J) :
    (twistedEquiv (hS.mono h) J (twistRes hS h J w)).val = (twistedEquiv hS J w).val := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,twisted_add,Submodule.coe_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add,map_add,twisted_add,Submodule.coe_add,ha,hb]
    | tmul f y =>
      rw [twistRes_tmul]
      apply op_ext
      intro p
      let z := onChart S p
      change applyOp _ (orderedRes h z).val = applyOp _ z.val
      rw [twisted_apply,twisted_apply,dualRes_apply,baseTensor_natural]
      rfl

end IsoComm.V19.Hilb.External

