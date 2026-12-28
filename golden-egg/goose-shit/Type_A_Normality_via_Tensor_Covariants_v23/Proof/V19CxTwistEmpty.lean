import Proof.V19CxTwistCorrect
import Proof.V19CxFixedGeometric

/-!
# Invariant vanishing for the two transforms

The geometric input-invariant assertion of Lemma 4.7 uses the
unmarked dual acyclicity only in the borderline degree.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Compress
open scoped Classical
variable {n m : ℕ}

theorem lemma42_plain (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n))
    (hmix : ∃ k i, (PrimeStratum P).p k = (PrimeStratum P).z i)
    (a : ℕ) (ha : 0 < a) (hr : (PrimeStratum P).rank ≤ a+1) :
    Subsingleton ((plain m J).H P.primeCompl a) :=
  plain_of_empty P J hmix a ha hr (Curve.twist_empty P a ha)

theorem lemma42_fixed (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n))
    (hmix : ∃ k i, (PrimeStratum P).p k = (PrimeStratum P).z i)
    (a : ℕ) (ha : 0 < a) (hr : (PrimeStratum P).rank ≤ a+1)
    (x : (twist m J).H P.primeCompl a)
    (hx : ∀ τ, (inputS J τ).onH P.primeCompl a x = x) : x = 0 :=
  fixed_of_empty P J hmix a ha hr (Curve.twist_empty P a ha) x hx

namespace Incidence
variable {P : Ideal (R n m)} [P.IsPrime] {J : Finset (Fin n)}

lemma op_drop {i : Fin n} (hi : i ∉ J) {S : Finset (Fin (count n m))} :
    operators S (insert i J) ≤ operators S J :=
  fun _ hx => mem_ops.mpr fun p => drop hi (mem_ops.mp hx p)

lemma op_restore {i : Fin n} (hi : i ∉ J) {S : Finset (Fin (count n m))}
    {b : R n m} (hb : inc S b ∈ universal S i)
    {x : Op n m} (hx : x ∈ operators S J) : b • x ∈ operators S (insert i J) := by
  apply mem_ops.mpr
  intro p
  change moment (embed n m p) (b • x) ∈ _
  rw [map_smul]
  exact restore hi hb (mem_ops.mp hx p)

lemma op_solve_insert {a : ℕ} {i : Fin n} (hi : i ∉ J) (hn : i ∉ (PrimeStratum P).swap.hits)
    (h : Solves (twist m J) P (K n m) a) : Solves (twist m (insert i J)) P (K n m) a := by
  obtain ⟨b,hb,hb'⟩ := away hn
  intro F hF hd
  obtain ⟨c,hc,G,hG,hG'⟩ := h F ⟨fun S => op_drop hi (hF.1 S),hF.2⟩ hd
  refine ⟨b*c,P.primeCompl.mul_mem hb hc,b • G,⟨?_,?_⟩,?_⟩
  · exact fun S => op_restore hi (hb' S) (hG.1 S)
  · intro S hs
    rw [Pi.smul_apply,hG.2 S hs,smul_zero]
  · rw [boundary_smul (K n m) b G,hG',mul_smul]

omit [P.IsPrime] in
lemma nohit (hP : ∀ i j, (PrimeStratum P).p i ≠ (PrimeStratum P).z j)
    (j : Fin n) : j ∉ (PrimeStratum P).swap.hits := by
  intro h
  obtain ⟨i,hi⟩ := ((PrimeStratum P).swap.mem_hits j).mp h
  exact hP i j hi

end Incidence

theorem plain_nohit (P : Ideal (R n m)) [P.IsPrime]
    (hP : ∀ i j, (PrimeStratum P).p i ≠ (PrimeStratum P).z j)
    (a : ℕ) (ha : 0 < a) :
    Subsingleton ((plain m (Finset.univ : Finset (Fin n))).H P.primeCompl a) := by
  apply (solves_iff _ _ (K n m) ha).mp
  apply Incidence.solve_subset (Finset.empty_subset _) (fun i _ _ => Incidence.nohit hP i)
  exact (solves_iff _ _ (K n m) ha).mpr (Curve.plain_empty P a ha)

theorem twist_nohit (P : Ideal (R n m)) [P.IsPrime]
    (hP : ∀ i j, (PrimeStratum P).p i ≠ (PrimeStratum P).z j)
    (a : ℕ) (ha : 0 < a) :
    Subsingleton ((twist m (Finset.univ : Finset (Fin n))).H P.primeCompl a) := by
  apply (solves_iff _ _ (K n m) ha).mp
  suffices ∀ J : Finset (Fin n), Solves (twist m J) P (K n m) a from this _
  intro J
  induction J using Finset.induction_on with
  | empty => exact (solves_iff _ _ (K n m) ha).mpr (Curve.twist_empty P a ha)
  | @insert i J hi ih => exact Incidence.op_solve_insert hi (Incidence.nohit hP i) ih

end IsoComm.V19.Hilb

