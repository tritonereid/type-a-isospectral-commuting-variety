import Proof.V19CovPuncMain

/-! # The support and the multiplicities of an ordered configuration -/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {m : ℕ} {ι : Type} [Fintype ι]

lemma multiplicities_sum (v : Fin m → ι) : ∑ i, multiplicities v i = m := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv v)
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  exact h

/-- The sum of the individual punctual dimensions. -/
lemma excess_sum (v : Fin m → ι) (hs : Function.Surjective v) :
    ∑ i, (multiplicities v i - 1) = m - Fintype.card ι := by
  rw [Finset.sum_tsub_distrib]
  · rw [multiplicities_sum]
    simp
  · exact fun i _ => mult_pos v hs i

omit [Fintype ι] in
lemma multiplicities_natCard (v : Fin m → ι) (i : ι) :
    multiplicities v i = Nat.card {j // v j = i} := Nat.card_eq_fintype_card.symm

/-- Multiplicity d at a point of the support means exactly d occurrences. -/
def multiplicity (x : Fin m → Fin 2 → k) (p : Set.range x) : ℕ :=
  multiplicities (Set.rangeFactorization x) p

omit [Field k] in
lemma multiplicity_count (x : Fin m → Fin 2 → k) (p : Set.range x) :
    multiplicity x p = Fintype.card {i // x i = p.val} := by
  rw [multiplicity,multiplicities_natCard,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff))

omit [Field k] in
lemma multiplicity_pos (x : Fin m → Fin 2 → k) (p : Set.range x) :
    0 < multiplicity x p :=
  mult_pos (Set.rangeFactorization x) Set.rangeFactorization_surjective p

variable [Algebra ℂ k]
open Cx Coloring

/-- The geometric point of the ordered plane determined by a tuple. -/
def orderedPoint (x : Fin m → Fin 2 → k) : R 0 m →ₐ[ℂ] k :=
  MvPolynomial.aeval (Sum.elim (fun _ => 0) (Sum.elim (fun i => x i 0) (fun i => x i 1)))

theorem tuple_orderedPoint (x : Fin m → Fin 2 → k) : tuple (orderedPoint x) = x := by
  funext i
  rw [tuple,orderedPoint,px,py,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  funext j
  fin_cases j <;> rfl

end IsoComm.V19.Hilb.Punctual
