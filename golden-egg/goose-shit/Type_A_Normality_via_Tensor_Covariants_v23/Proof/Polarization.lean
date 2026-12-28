import Proof.PolarAux

/-!
# Reduction to the fully polarized interpolation problem

Polarize one original row at a time. Summing after merging the direction
back recovers a scalar multiple of the initial polynomial by Euler's formula.
When all the matrix degree lies in the new directions, exactly n*d rows
remain and each occurs exactly once.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial FischerRows PolarStep

theorem interpolation_of_polar (n d : ℕ)
    (h : ∀ P : PolyR n (n*d),
      IsWeightedHomogeneous (columnWeight n (n*d)) P (fun _ => d) →
      PairDivisible d P →
      IsWeightedHomogeneous (rowWeights n (n*d)) P (fun _ => 1) →
      Generated d P) (r : ℕ) : Interpolation n r d := by
  have aux (q : ℕ) (hq : q ≤ n*d) (P : PolyR n (r+q))
      (hw : IsWeightedHomogeneous (columnWeight n (r+q)) P (fun _ => d))
      (hp : PairDivisible d P) (hm : Marked r q P) : Generated d P := by
    induction hq using Nat.decreasingInduction with
    | self =>
      have hg := h _ (act_weight (takeNew r (n*d)) hw) (act_pair _ hp) (takeNew_linear hm)
      have ht := act_generated (putNew r (n*d)) hg
      rwa [putNew_takeNew hw hm rfl] at ht
    | of_succ q hq ih =>
      have he (i : Fin r) : Generated d (Row.euler (Fin.castAdd q i) P) :=
        Row.close_generated _ (ih _ (polar_weight _ hw) (polar_pair _ hp) (hm.polar i))
      have hg : Generated d (∑ i : Fin r, Row.euler (Fin.castAdd q i) P) :=
        Generated.sum fun i _ => he i
      rw [euler_sum hw hm] at hg
      have hz : ((n*d-q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hq
      simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using hg.smul ((n*d-q : ℕ) : ℂ)⁻¹
  intro P hw hp
  exact aux 0 (Nat.zero_le _) P hw hp (fun i => Fin.elim0 i)

end IsoComm.Chart
