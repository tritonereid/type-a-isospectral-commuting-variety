import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Scalar extension and the dual of a finite projective module
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open TensorProduct Module

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module.Finite A M] [Projective A M]
  [AddCommGroup N] [Module B N]

def liftDual (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Projective A M] :
    B ⊗[A] Dual A M ≃ₗ[B] (M →ₗ[A] B) := by
  let e := (TensorProduct.comm A B (Dual A M)).trans (dualTensorHomEquiv A M B)
  refine LinearEquiv.ofBijective (⟨e.toLinearMap.toAddHom,?_⟩ : B ⊗[A] Dual A M →ₗ[B] M →ₗ[A] B)
    e.bijective
  intro r x
  change e (r • x) = r • e x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]
  | tmul s f =>
    apply LinearMap.ext
    intro v
    rw [smul_tmul']
    change f v • (r * s) = r * (f v • s)
    rw [Algebra.smul_def,Algebra.smul_def]
    exact mul_left_comm _ _ _

def dualChange (e : B ⊗[A] M ≃ₗ[B] N) :
    B ⊗[A] Dual A M ≃ₗ[B] Dual B N :=
  ((liftDual A B M).trans (LinearMap.liftBaseChangeEquiv B)).trans (Dual.congr e)

lemma dualChange_apply (e : B ⊗[A] M ≃ₗ[B] N) (x : B) (f : Dual A M) (y : M) :
    dualChange e (x ⊗ₜ[A] f) (e (1 ⊗ₜ[A] y)) = x * algebraMap A B (f y) := by
  change LinearMap.liftBaseChange B (liftDual A B M (x ⊗ₜ[A] f)) (e.symm (e _)) = _
  rw [LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul,one_smul]
  change f y • x = _
  rw [Algebra.smul_def,mul_comm]

end IsoComm.V19.Hilb.Frame

