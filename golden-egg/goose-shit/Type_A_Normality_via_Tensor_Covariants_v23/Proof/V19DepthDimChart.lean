import Proof.V19DepthDimBase
import Proof.V19DepthDimRatio
import Proof.V19CovStrict

/-! # Strict dimension estimate for the collision locus off the x-chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Dimension
open scoped Classical TensorProduct
open Curve
variable {n m : ℕ}

lemma strict_of_succ {x : WithBot ℕ∞} {d : ℕ} (h : x + 1 ≤ ↑d) : x < ↑d := by
  by_contra! h'
  have hh := (add_le_add_left h' 1).trans h
  rw [← Nat.cast_one (R:=WithBot ℕ∞),← Nat.cast_add,Nat.cast_le] at hh
  omega

lemma combined {x b c : WithBot ℕ∞} {r p d : ℕ} (s : Prop) [Decidable s]
    (hr : r ≤ p) (hx : x ≤ b + c) (hb : b + ↑(2 * p + if s then 0 else 1) ≤ ↑d)
    (hc : c ≤ ↑p) (hc' : s → c + 1 ≤ ↑p) : x + ↑r < ↑d := by
  apply strict_of_succ
  refine le_trans (add_le_add_left (add_le_add_left hx _) _) (le_trans ?_ hb)
  rw [add_assoc,add_assoc]
  apply add_le_add_right
  rw [← add_assoc]
  by_cases hs : s
  · rw [ite_eq_left hs,add_zero,add_right_comm]
    refine le_trans (add_le_add_left (hc' hs) _) ?_
    rw [← Nat.cast_add,Nat.cast_le]
    omega
  · rw [ite_eq_right hs]
    refine le_trans (add_le_add_left (add_le_add_left hc _) _) ?_
    rw [← Nat.cast_one (R:=WithBot ℕ∞),← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
    omega

theorem chart {S : Finset (Fin (count n m))} (a : ↥S)
    (rep : Fin m → Fin m) (D : Finset (Fin m)) (hr : ∀ i ∈ D, rep i ∉ D)
    (Q : Ideal (U S)) [Q.IsPrime] (hx : ∀ i ∈ D, inc S (dx n rep i) ∈ Q)
    (hy : ∀ i ∈ D, inc S (dy n rep i) ∈ Q) (hu : ratioAt a ∈ Q) :
    ringKrullDim (U S ⧸ Q) + D.card < (↑(2*(m+n)) : WithBot ℕ∞) := by
  let P := Q.under (R n m)
  have : P.IsPrime := Ideal.comap_isPrime Q _
  have : Algebra.FiniteType (R n m) (U S) := Fiber.chart_finite S
  have : Algebra.FiniteType ℂ (U S) := .trans (inferInstance : Algebra.FiniteType ℂ (R n m)) inferInstance
  have h := tower_cut ℂ P Q rfl (ratioAt a) hu
  refine combined (Separates P) (card_le P rep D hr hx hy) h (dim_base P) ?_ ?_
  · exact (ringKrullDim_quotient_le _).trans (fiber_dim_all P S)
  · exact fiber_dim_strict_x P a

end IsoComm.V19.Hilb.Dimension
