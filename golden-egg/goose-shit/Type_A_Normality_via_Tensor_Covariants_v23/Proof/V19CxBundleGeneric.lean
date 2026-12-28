import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Rebracketing an exterior product with an arbitrary bundle factor
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct
open scoped Classical

variable {A : Type} [CommRing A]


variable {M E N L : Type} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  [AddCommMonoid L] [Module A L] [AddCommMonoid E] [Module A E]

def tensorCongr (e : (M ⊗[A] N) ≃ₗ[A] L) (E : Type) [AddCommMonoid E] [Module A E] :
    (M ⊗[A] (E ⊗[A] N)) ≃ₗ[A] (L ⊗[A] E) :=
  (TensorProduct.congr (LinearEquiv.refl A M) (TensorProduct.comm A E N)).trans
    ((TensorProduct.assoc A M N E).symm.trans (TensorProduct.congr e (LinearEquiv.refl A E)))

lemma tensorCongr_tmul (e : (M ⊗[A] N) ≃ₗ[A] L) (x : M) (v : E) (y : N) :
    tensorCongr e E (x ⊗ₜ[A] (v ⊗ₜ[A] y)) = e (x ⊗ₜ[A] y) ⊗ₜ[A] v := by
  simp [tensorCongr]

end IsoComm.V19.Hilb.External

