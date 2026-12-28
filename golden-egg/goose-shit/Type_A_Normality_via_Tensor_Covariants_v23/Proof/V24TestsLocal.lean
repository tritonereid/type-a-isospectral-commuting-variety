import Proof.V24TestsSplit
import Proof.V24FixedLocal

/-! # Polynomial tests and a split bundle sequence on each determinant chart -/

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

abbrev Vector (S : Finset (Fin (count n m))) := Gen n m → A S

def test (S : Finset (Fin (count n m))) (p : R n m) : Dual S →ₗ[A S] A S :=
  LinearMap.applyₗ (onChart S p)

def tests (S : Finset (Fin (count n m))) : Dual S →ₗ[A S] Vector S :=
  LinearMap.pi fun i => test S (generator n m i)

lemma at_one (p : R n m) (x : Dual S) :
    test S p x = Fixed.Trace.evaluation S (dualQ S p x) := by
  change x (onChart S p) = x (onChart S p * 1)
  rw [mul_one]

def reconstruct (hS : S.Nonempty) : Vector S →ₗ[A S] Dual S where
  toFun v := ∑ i, v i • Procesi.dual hS i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

lemma recover (hS : S.Nonempty) (x : Dual S) : reconstruct hS (tests S x) = x := by
  apply LinearMap.ext
  intro y
  have h := congrArg x (Procesi.expand hS y)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  change (∑ i, x (onChart S (generator n m i)) • Procesi.dual hS i) y = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

lemma test_natural (hS : S.Nonempty) (h : S ⊆ T) (p : R n m) (x : Dual S) :
    inclBase h (test S p x) = test T p (dualRes hS h x) :=
  (dualRes_apply hS h x (onChart S p)).symm

lemma natural (hS : S.Nonempty) (h : S ⊆ T) (x : Dual S) :
    powers (inclBase h) (Gen n m) (tests S x) = tests T (dualRes hS h x) :=
  funext fun i => test_natural hS h (generator n m i) x

abbrev Residual (S : Finset (Fin (count n m))) := Coker (tests S)

lemma residual_finite (S : Finset (Fin (count n m))) : Module.Finite (A S) (Residual S) :=
  Module.Finite.of_surjective (drop (tests S)) (drop_surjective _)

lemma residual_projective (hS : S.Nonempty) : Module.Projective (A S) (Residual S) :=
  Module.Projective.of_split _ _ (section_split (tests S) (reconstruct hS) (recover hS))

end IsoComm.V23.Tests
