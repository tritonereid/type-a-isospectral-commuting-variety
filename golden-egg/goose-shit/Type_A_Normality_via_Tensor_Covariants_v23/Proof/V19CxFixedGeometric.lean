import Proof.V19CxOnePoint
import Proof.V19CxGeo
import Proof.V19FixedH

/-!
# Invariant vanishing along a mixed stratum

Above the special fiber dimension use the affine contraction directly.
In the borderline degree there can be at most one incident spectator.
The alternating operator projection handles its universal ideal.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Compress
open scoped Classical

variable {n m : ℕ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

theorem plain_of_one_hit (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n)) (a : ℕ)
    (h : (PrimeStratum P).swap.hits.card ≤ 1)
    (ha : 0 < a) (hd : (PrimeStratum P).pfiber ≤ a)
    (he : Subsingleton ((twist m (∅ : Finset (Fin n))).H P.primeCompl a)) :
    Subsingleton ((plain m J).H P.primeCompl a) := by
  apply (solves_iff _ _ (K n m) ha).mp
  by_cases hh : ∃ i ∈ J, i ∈ (PrimeStratum P).swap.hits
  · obtain ⟨i,hi,hu⟩ := hh
    apply Incidence.solve_subset (Finset.singleton_subset_iff.mpr hi)
    · intro j _ hj hv
      exact hj (Finset.mem_singleton.mpr (Finset.card_le_one.mp h j hv i hu))
    exact (solves_iff _ _ (K n m) ha).mpr (Shrink.single_top (small_weights P) i ha hd he)
  apply Incidence.solve_subset (Finset.empty_subset J) (fun i hi _ hu => hh ⟨i,hi,hu⟩)
  apply (solves_iff _ _ (K n m) ha).mpr
  apply (Cube.exact_iff _ _ _).mp
  exact (vanish_iff _ _ _).mp fun x _ => he.elim x 0

theorem plain_of_empty (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n))
    (hmix : ∃ k i, (PrimeStratum P).p k = (PrimeStratum P).z i)
    (a : ℕ) (ha : 0 < a) (hr : (PrimeStratum P).rank ≤ a+1)
    (he : Subsingleton ((twist m (∅ : Finset (Fin n))).H P.primeCompl a)) :
    Subsingleton ((plain m J).H P.primeCompl a) := by
  by_cases h : (PrimeStratum P).pfiber < a
  · exact plain_vanish P J a h
  have hu := (PrimeStratum P).inequality7
  have hv := (PrimeStratum P).fiber_lt hmix
  exact plain_of_one_hit P J a (by omega) ha (by omega) he

theorem fixed_of_empty (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n))
    (hmix : ∃ k i, (PrimeStratum P).p k = (PrimeStratum P).z i)
    (a : ℕ) (ha : 0 < a) (hr : (PrimeStratum P).rank ≤ a+1)
    (he : Subsingleton ((twist m (∅ : Finset (Fin n))).H P.primeCompl a))
    (x : (twist m J).H P.primeCompl a)
    (hx : ∀ τ, (inputS J τ).onH P.primeCompl a x = x) : x = 0 :=
  (vanish_iff J P.primeCompl a).mpr
    ((Cube.exact_iff _ _ _).mpr (plain_of_empty P J hmix a ha hr he)) x hx

end IsoComm.V19.Hilb
