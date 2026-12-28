import Proof.V24TestsLocal

/-! # Projection, insertion and polynomial evaluation with an arbitrary tensor factor -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Procesi
variable {n m : ℕ} {S T W : Finset (Fin (count n m))}

open TensorProduct
variable (S : Finset (Fin (count n m))) (M : Type) [AddCommGroup M] [Module (A S) M]

def get (t : Gen n m) : Vector S ⊗[A S] M →ₗ[A S] M :=
  (TensorProduct.lid (A S) M).toLinearMap.comp
    ((LinearMap.proj t : Vector S →ₗ[A S] A S).rTensor M)

def put (t : Gen n m) : M →ₗ[A S] Vector S ⊗[A S] M :=
  TensorProduct.mk (A S) (Vector S) M (Pi.single t 1)

lemma get_tmul (t : Gen n m) (v : Vector S) (x : M) :
    get S M t (v ⊗ₜ[A S] x) = v t • x := rfl

lemma put_apply (t : Gen n m) (x : M) :
    put S M t x = Pi.single t 1 ⊗ₜ[A S] x := rfl

lemma get_put (t u : Gen n m) (x : M) :
    get S M t (put S M u x) = if t = u then x else 0 := by
  rw [put_apply,get_tmul]
  by_cases h : t = u <;> simp [h]

lemma assemble_all (x : Vector S ⊗[A S] M) :
    ∑ t, put S M t (get S M t x) = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,Finset.sum_add_distrib,ha,hb]
  | tmul v y =>
    have h (t : Gen n m) : v t • (Pi.single t 1 : Vector S) = Pi.single t (v t) := by
      funext u
      by_cases h : u = t <;> simp [h]
    simp only [get_tmul,put_apply,← smul_tmul,h,← sum_tmul,Finset.univ_sum_single]

lemma test_action (t : Gen n m) (x : Dual S ⊗[A S] M) :
    get S M t ((tests S).rTensor M x) =
      Fixed.Trace.contraction S M ((dualQ S (generator n m t)).rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul f x =>
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,get_tmul,Fixed.Trace.contraction_tmul]
    exact congrArg (· • x) (at_one _ f)

variable {S} {M : Type} [AddCommGroup M] [Module (A S) M]
variable {N : Type} [AddCommGroup N] [Module (A T) N]

lemma get_natural (h : S ⊆ T) (r : M →ₛₗ[inclBase h] N) (t : Gen n m)
    (x : Vector S ⊗[A S] M) :
    get T N t (TensorProduct.map (powers (inclBase h) (Gen n m)) r x) = r (get S M t x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul f y =>
    rw [map_tmul,get_tmul,get_tmul,map_smulₛₗ]
    rfl

lemma put_natural (h : S ⊆ T) (r : M →ₛₗ[inclBase h] N) (t : Gen n m) (x : M) :
    put T N t (r x) =
      TensorProduct.map (powers (inclBase h) (Gen n m)) r (put S M t x) := by
  rw [put_apply,put_apply,map_tmul]
  have e : powers (inclBase h) (Gen n m) (Pi.single t 1) = Pi.single t 1 := by
    funext u
    change inclBase h ((Pi.single t 1 : Vector S) u) = _
    by_cases he : u = t <;> simp [he]
  rw [e]

end IsoComm.V23.Tests
