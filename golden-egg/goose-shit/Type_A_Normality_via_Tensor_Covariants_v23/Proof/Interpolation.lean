import Proof.Main

/-!
# General polynomial interpolation

The same signed projection and opposite-parity induction work for
arbitrary numbers of rows and all positive determinant degrees.
-/
namespace IsoComm.Chart
open Stair Stair.ModulePath

theorem interpolation_all (n r d : ℕ) : Interpolation n r d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact interpolation_zero n r
  match n with
  | 0 => exact Block.interpolation_small r d 0 (by decide)
  | 1 => exact Block.interpolation_small r d 1 (by decide)
  | n+2 =>
    apply interpolation_of_polar
    intro P hw hp hr
    obtain ⟨S,F,hS,he⟩ := poly_exists hw hr
    refine parity_generation hd ?_ P ⟨S,F,hS,he⟩ hp
    intro Q hs hq ho k ih
    have hQ : opposite d Q := ho
    exact hQ.of_gap (gap_induction (fun _ => all_sharp) ih hs hq (hQ.order hq))

theorem generation_iff {n r d : ℕ} {P : PolyR n r} :
    Generated d P ↔
      MvPolynomial.IsWeightedHomogeneous (columnWeight n r) P (fun _ => d) ∧
      PairDivisible d P :=
  ⟨fun h => ⟨h.weight,h.pair⟩,fun h => interpolation_all n r d P h.1 h.2⟩

end IsoComm.Chart

