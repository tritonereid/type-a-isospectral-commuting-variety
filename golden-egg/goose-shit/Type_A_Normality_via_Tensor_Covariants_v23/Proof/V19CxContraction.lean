import Mathlib.LinearAlgebra.Contraction

/-!
# Tensor contraction using finite projectivity
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct
open scoped Classical

variable {A : Type} [CommSemiring A]


variable {M N L : Type} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  [AddCommMonoid L] [Module A L] [Module.Finite A M] [Module.Projective A M]

def contract (e : (M ⊗[A] N) ≃ₗ[A] L) :
    (M ⊗[A] (Module.Dual A M ⊗[A] N)) ≃ₗ[A] (M →ₗ[A] L) :=
  (TensorProduct.leftComm A M (Module.Dual A M) N).trans
    ((dualTensorHomEquiv A M (M ⊗[A] N)).trans
       ((LinearEquiv.refl A M).arrowCongr e))

lemma contract_tmul (e : (M ⊗[A] N) ≃ₗ[A] L) (x : M) (f : Module.Dual A M)
    (y : N) (z : M) : contract e (x ⊗ₜ[A] (f ⊗ₜ[A] y)) z = f z • e (x ⊗ₜ[A] y) :=
  by simp [contract]

end IsoComm.V19.Hilb.External

