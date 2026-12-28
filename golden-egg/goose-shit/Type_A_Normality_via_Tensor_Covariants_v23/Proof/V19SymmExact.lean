import Proof.V19SymmLocal
import Proof.V19CxSquare

/-!
# Lemma 4.2 for the complex of reduced polygraphs

At every prime, positive-degree cohomology vanishes in degrees ≥ r−1.
Here r counts all independent equalities at that prime, including those
between two free variables. In the case of distinct eigenvalues, the
complex is exact in every positive degree, including below r−1.
-/

noncomputable section
namespace IsoComm.V19.Cx.Symm

open Coloring
open scoped Classical

variable {n m : ℕ} {P : Ideal (TestPoly n m)} [P.IsPrime]

omit [P.IsPrime] in
lemma solve_top (F : Row n m) (a : ℕ) (h : (PrimeStratum P).hits.card ≤ a + 1) :
    ∃ G : Row n m, ∀ D : Finset (Fin m), D.card = a+1 → D ⊆ (PrimeStratum P).hits →
      bd G D = F D := by
  by_cases he : (PrimeStratum P).hits.card = a + 1
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (PrimeStratum P).hits.card by omega)
    refine ⟨fill i F,fun D hd hD => bd_fill_belongs F ?_⟩
    rwa [Finset.eq_of_subset_of_card_le hD (by omega)]
  · exact ⟨0,fun D hd hD => by have := Finset.card_le_card hD; omega⟩

lemma solve_injective (F : Row n m) (a : ℕ) (s : P.primeCompl)
    (h : LocalizedModule.mk (component (a+1+1) (bd F)) s = 0)
    (hz : Function.Injective (PrimeStratum P).z) :
    ∃ G : Row n m, LocalizedModule.mk (component (a+1) (bd G)) s =
      LocalizedModule.mk (component (a+1) F) s := by
  obtain ⟨c,hc,hm⟩ := exists_match P
  have hy : Cycle c (PrimeStratum P).hits (a+1) F :=
    fun D hd he => local_zero h he (hc.truncate hd) (match_trunc hm D)
  obtain ⟨G,hG⟩ := contract hc (Nat.succ_pos a) hy
  refine ⟨G,local_eq s (fun D hd b hb hn => ?_)⟩
  have hD := hn.subset_hits hb
  rw [unique_match hz hc hm hb hn hD]
  exact hG D hD hd

/-- General upper bound for the stalk of the invariant complex. -/
theorem local_exact (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ)
    (ha : (PrimeStratum P).hits.card ≤ a + 1 ∨ Function.Injective (PrimeStratum P).z) :
    Function.Exact (LocalizedModule.map P.primeCompl ((polyCube n m).d a))
      (LocalizedModule.map P.primeCompl ((polyCube n m).d (a+1))) := by
  intro y
  constructor
  · induction y using LocalizedModule.induction_on with
    | _ y s =>
      obtain ⟨F,rfl⟩ := component_surj _ _ _ y
      rw [LocalizedModule.map_mk,component_d]
      intro h
      suffices ∃ G : Row n m, LocalizedModule.mk (component (a+1) (bd G)) s =
          LocalizedModule.mk (component (a+1) F) s by
        obtain ⟨G,hG⟩ := this
        exact ⟨LocalizedModule.mk (component a G) s,by rw [LocalizedModule.map_mk,component_d,hG]⟩
      rcases ha with he|hz
      · obtain ⟨G,hG⟩ := solve_top F a he
        exact ⟨G,local_eq s (fun D hd _ hb hm => by rw [hG D hd (hm.subset_hits hb)])⟩
      · exact solve_injective F a s h hz
  · rintro ⟨x,rfl⟩
    induction x using LocalizedModule.induction_on with
    | _ x s =>
      rw [LocalizedModule.map_mk,LocalizedModule.map_mk,Cube.d_d,LocalizedModule.zero_mk]

/-- The bound claimed in Lemma 4.2, without needing the mixed coincidence
hypothesis or r ≥ 2 when testing degrees a+1. -/
theorem lemma42_poly (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ)
    (ha : (PrimeStratum P).rank ≤ a + 2) :
    Function.Exact (LocalizedModule.map P.primeCompl ((polyCube n m).d a))
      (LocalizedModule.map P.primeCompl ((polyCube n m).d (a+1))) := by
  apply local_exact P a
  by_cases h : (PrimeStratum P).hits.card ≤ a + 1
  · exact Or.inl h
  · exact Or.inr ((PrimeStratum P).z_injective (by
      have := (PrimeStratum P).hits_le
      omega))

end IsoComm.V19.Cx.Symm
