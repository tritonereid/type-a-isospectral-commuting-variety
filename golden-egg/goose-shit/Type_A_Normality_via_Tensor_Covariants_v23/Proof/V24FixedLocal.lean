import Proof.V24FixedTrace
import Proof.V23GeometricTensor

/-!
# The local splitting with an arbitrary tensor factor

For an arbitrary module over the unordered affine chart, tensor with
the normalized trace and contract by evaluation at one. These are
inverse on the invariant tensors even without a flatness assumption.
-/

noncomputable section
namespace IsoComm.V23.Fixed.Trace
open TensorProduct
open V19 V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Smooth
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ} (S : Finset (Fin (count n m)))
variable (M : Type) [AddCommGroup M] [Module (A S) M]

def insertion : M →ₗ[A S] Dual S ⊗[A S] M :=
  TensorProduct.mk (A S) (Dual S) M (mean S)

def evaluation : Dual S →ₗ[A S] A S := LinearMap.applyₗ (1 : U S)

def contraction : Dual S ⊗[A S] M →ₗ[A S] M :=
  (TensorProduct.lid (A S) M).toLinearMap.comp ((evaluation S).rTensor M)

lemma contraction_tmul (f : Dual S) (x : M) :
    contraction S M (f ⊗ₜ[A S] x) = f 1 • x := rfl

lemma contraction_insertion (x : M) :
    contraction S M (insertion S M x) = x := by
  change contraction S M (mean S ⊗ₜ[A S] x) = x
  rw [contraction_tmul, mean_one, one_smul]

lemma tensor_one (x : Dual S ⊗[A S] M) : (dualS S 1).rTensor M x = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul f y => rw [LinearMap.rTensor_tmul, dual_one]

lemma tensor_mul (σ τ : Orderings m) (x : Dual S ⊗[A S] M) :
    (dualS S (σ * τ)).rTensor M x =
      (dualS S σ).rTensor M ((dualS S τ).rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | tmul f y => rw [LinearMap.rTensor_tmul, dual_mul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]

lemma insertion_contraction (x : Dual S ⊗[A S] M) :
    insertion S M (contraction S M x) =
      scale S • (∑ σ : Orderings m, (dualS S σ).rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, ha, hb, Finset.sum_add_distrib, smul_add]
  | tmul f y =>
    rw [contraction_tmul]
    change mean S ⊗ₜ[A S] (f 1 • y) = _
    simp only [LinearMap.rTensor_tmul, ← sum_tmul]
    rw [TensorProduct.smul_tmul', dual_average, TensorProduct.smul_tmul]

variable {S} {T : Finset (Fin (count n m))}
variable {M : Type} [AddCommGroup M] [Module (A S) M]
variable {N : Type} [AddCommGroup N] [Module (A T) N]

lemma insertion_natural (hS : S.Nonempty) (h : S ⊆ T)
    (r : M →ₛₗ[inclBase h] N) (x : M) :
    insertion T N (r x) = TensorProduct.map (dualRes hS h) r (insertion S M x) := by
  change mean T ⊗ₜ[A T] r x =
    TensorProduct.map (dualRes hS h) r (mean S ⊗ₜ[A S] x)
  rw [map_tmul, mean_res]

lemma contraction_natural (hS : S.Nonempty) (h : S ⊆ T)
    (r : M →ₛₗ[inclBase h] N) (x : Dual S ⊗[A S] M) :
    contraction T N (TensorProduct.map (dualRes hS h) r x) = r (contraction S M x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul f y =>
    rw [map_tmul, contraction_tmul, contraction_tmul, map_smulₛₗ]
    exact congrArg (· • r y) (dualRes_apply hS h f 1)

end IsoComm.V23.Fixed.Trace
