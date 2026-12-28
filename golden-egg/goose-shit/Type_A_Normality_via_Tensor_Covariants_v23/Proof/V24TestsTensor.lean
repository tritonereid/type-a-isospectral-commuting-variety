import Proof.V24TestsExact
import Proof.V24TestsDiagram
import Proof.V23GeometricModels
import Proof.V24FlatMain

/-! # Short exactness on the Hilbert scheme and after tensoring and pullback -/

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

open Cartesian Geometric

abbrev row (n m : ℕ) := sequence (allEvaluations n m) (quotient n m)
  (fun i => drop_exact (tests i.val))

theorem short_exact (n m : ℕ) : (row n m).ShortExact :=
  on_charts _ _ _ (fun i => Function.LeftInverse.injective
    (show Function.LeftInverse (reconstruct i.property) (tests i.val) from recover i.property))
    (fun i => drop_surjective (tests i.val))

lemma inject_tensor (hS : S.Nonempty) (M : Type) [AddCommGroup M] [Module (A S) M] :
    Function.Injective ((tests S).rTensor M) := by
  have h : (reconstruct hS).comp (tests S) = LinearMap.id := LinearMap.ext (recover hS)
  have e : Function.LeftInverse ((reconstruct hS).rTensor M) ((tests S).rTensor M) := by
    intro x
    rw [← LinearMap.rTensor_comp_apply,h,LinearMap.rTensor_id]
    rfl
  exact e.injective

variable (E : Cartesian (bAtlas n m))

abbrev tensorRow := sequence ((allEvaluations n m).tensorRight E)
  ((quotient n m).tensorRight E)
  (fun i => rTensor_exact (E.obj i) (drop_exact (tests i.val)) (drop_surjective _))

theorem tensor_short : (tensorRow E).ShortExact :=
  on_charts _ _ _ (fun i => inject_tensor i.property (E.obj i))
    (fun i => LinearMap.rTensor_surjective (E.obj i) (drop_surjective _))

abbrev orderedRow := (tensorRow E).map (Scheme.Modules.pullback (pr₁ n m))

theorem ordered_short : (orderedRow E).ShortExact := by
  have := Glued.flat n m
  have := FlatPull.exact (pr₁ n m)
  exact (tensor_short E).map_of_exact _

theorem sequence5 (n m : ℕ) :
    (orderedRow (baseSix n m)).ShortExact ∧
      (orderedRow (baseSix n m)).X₁ = Geometric.five n m ∧
      (orderedRow (baseSix n m)).X₃ = orderedSheaf ((residual n m).tensor (baseSix n m)) :=
  ⟨ordered_short _,rfl,rfl⟩

end IsoComm.V23.Tests
