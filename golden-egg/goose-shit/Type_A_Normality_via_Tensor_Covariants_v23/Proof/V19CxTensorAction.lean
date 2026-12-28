import Proof.V19CxTwisted

/-!
# The two input actions of Definition 3.5 on tensor factors
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


open Cx Coloring

def permMap (S : Finset (Fin (count n m))) (σ : Orderings m) :
    U S →ₗ[base n m S] U S where
  toFun := reorder S σ
  map_add' := map_add _
  map_smul' b x := by
    apply Subtype.ext
    change perm n σ (b.val * x.val) = b.val * perm n σ x.val
    rw [map_mul,b.property.2 σ]

def multMap (S : Finset (Fin (count n m))) (p : R n m) :
    U S →ₗ[base n m S] U S where
  toFun x := onChart S p * x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def dualS (S : Finset (Fin (count n m))) (σ : Orderings m) : Module.End (base n m S) (Dual S) :=
  (permMap S σ⁻¹).dualMap

def dualQ (S : Finset (Fin (count n m))) (p : R n m) : Module.End (base n m S) (Dual S) :=
  (multMap S p).dualMap

def onDual (J : Finset (Fin n)) (g : Module.End (base n m S) (Dual S)) :
    Module.End (base n m S) (Twisted S J) :=
  (g.rTensor (BaseTensor S J)).lTensor (U S)

lemma onDual_tmul (J : Finset (Fin n)) (g : Module.End (base n m S) (Dual S))
    (x : U S) (f : Dual S) (y : BaseTensor S J) :
    onDual J g (x ⊗ₜ[base n m S] (f ⊗ₜ[base n m S] y)) =
      x ⊗ₜ[base n m S] (g f ⊗ₜ[base n m S] y) := rfl

theorem input_S (hS : S.Nonempty) (J : Finset (Fin n)) (σ : Orderings m) (w : Twisted S J) :
    (twistedEquiv hS J (onDual J (dualS S σ) w)).val = opS n σ (twistedEquiv hS J w).val := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,twisted_add,Submodule.coe_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add,map_add,twisted_add,Submodule.coe_add,ha,hb]
    | tmul f y =>
      rw [onDual_tmul]
      apply op_ext
      intro p
      rw [apply_opS]
      let z := onChart S p
      change applyOp _ z.val = applyOp _ (permMap S σ⁻¹ z).val
      rw [twisted_apply,twisted_apply]
      rfl

theorem input_Q (hS : S.Nonempty) (J : Finset (Fin n)) (p : R n m) (w : Twisted S J) :
    (twistedEquiv hS J (onDual J (dualQ S p) w)).val =
      pre (embed n m p) (twistedEquiv hS J w).val := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,twisted_add,Submodule.coe_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add,map_add,twisted_add,Submodule.coe_add,ha,hb]
    | tmul f y =>
      rw [onDual_tmul]
      apply op_ext
      intro q
      rw [apply_pre]
      let z := onChart S q
      change applyOp _ z.val = applyOp _ (multMap S p z).val
      rw [twisted_apply,twisted_apply]
      rfl

end IsoComm.V19.Hilb.External

