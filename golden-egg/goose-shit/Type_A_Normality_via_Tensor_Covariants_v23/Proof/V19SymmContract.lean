import Proof.V19SymmSimplex
import Proof.V19SymmSub

/-!
# A contraction after commuting graph substitutions

We choose an active coordinate i. Before applying the ordinary simplex
homotopy in that coordinate, evaluate pᵢ at its assigned eigenvalue.
The remaining cocycle is zero on every face containing i. Iterating
eliminates all positive-degree faces.
-/

noncomputable section
namespace IsoComm.V19.Cx.Symm

open Coloring
variable {n m d : ℕ} {D E H : Finset (Fin m)} {i : Fin m} {c : Labels n m}

abbrev Row (n m : ℕ) := FamilyR (TestPoly n m) m

def restrict (c : Labels n m) (D : Finset (Fin m)) (F : Row n m) : Row n m :=
  fun E => sub c D (F E)

lemma sub_sign (c : Labels n m) (D E : Finset (Fin m)) (i : Fin m) :
    sub c D (sign (TestPoly n m) E i) = sign (TestPoly n m) E i := by
  simp [sign]

lemma bd_restrict (c : Labels n m) (D : Finset (Fin m)) (F : Row n m) :
    bd (restrict c D F) = restrict c D (bd F) := by
  funext E
  simp only [bd,restrict,map_sum,map_mul,sub_sign]

lemma commute (hc : Valid H c) (hD : D ⊆ H) (hE : E ⊆ H) (x : TestPoly n m) :
    sub c D (sub c E x) = sub c E (sub c D x) := by
  rw [sub_sub hc hD hE,sub_sub hc hE hD,Finset.union_comm]

def Cycle (c : Labels n m) (H : Finset (Fin m)) (d : ℕ) (F : Row n m) : Prop :=
  ∀ E ⊆ H, E.card = d + 1 → sub c E (bd F E) = 0

lemma Cycle.diff (hc : Valid H c) {F : Row n m} (h : Cycle c H d F) (hi : i ∈ H) :
    Cycle c H d (F - restrict c {i} F) := by
  intro E hE hd
  rw [bd_sub,bd_restrict,Pi.sub_apply,map_sub,restrict,
    commute hc hE (Finset.singleton_subset_iff.mpr hi),h E hE hd,map_zero,sub_zero]

lemma inserted (hc : Valid H c) {F : Row n m} (h : Cycle c H d F) (hi : i ∈ H)
    (hE : E ⊆ H) (he : E.card = d) :
    sub c E (bd (fill i (restrict c {i} F)) E) = sub c E (restrict c {i} F E) := by
  have h' := congrArg (sub c E) (contraction i (restrict c {i} F) E)
  rw [map_add] at h'
  suffices sub c E (fill i (bd (restrict c {i} F)) E) = 0 by
    rwa [this,add_zero] at h'
  by_cases hi' : i ∈ E
  · simp [fill,hi']
  rw [fill,ite_eq_right hi',map_mul,bd_restrict,restrict,sub_sub hc hE
    (Finset.singleton_subset_iff.mpr hi), Finset.union_singleton, h _
    (Finset.insert_subset hi hE) (by rw [Finset.card_insert_of_notMem hi',he]),mul_zero]

theorem contract_aux (hc : Valid H c) (hd : 0 < d) (K : Finset (Fin m)) (hK : K ⊆ H)
    (F : Row n m) (h : Cycle c H d F)
    (hk : ∀ E ⊆ H, E.card = d → ¬ E ⊆ K → sub c E (F E) = 0) :
    ∃ G : Row n m, ∀ E ⊆ H, E.card = d → sub c E (bd G E) = sub c E (F E) := by
  induction K using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨0,fun E hE he => ?_⟩
    have hn : ¬ E ⊆ ∅ := fun h₀ => by
      have hl := Finset.card_le_card h₀
      rw [he, Finset.card_empty] at hl
      exact hd.not_ge hl
    rw [hk E hE he hn]
    simp [bd]
  | @insert i K hi ih =>
    obtain ⟨hiH,hKH⟩ := Finset.insert_subset_iff.mp hK
    have hk' : ∀ E ⊆ H, E.card = d → ¬ E ⊆ K → sub c E ((F - restrict c {i} F) E) = 0 := by
      intro E hE he hne
      rw [Pi.sub_apply,map_sub,restrict]
      by_cases hiE : i ∈ E
      · rw [sub_of_subset hc hE (Finset.singleton_subset_iff.mpr hiE),sub_self]
      have hn : ¬ E ⊆ insert i K := by
        intro hs
        apply hne
        intro k hmem
        exact (Finset.mem_insert.mp (hs hmem)).resolve_left (ne_of_mem_of_not_mem hmem hiE)
      rw [commute hc hE (Finset.singleton_subset_iff.mpr hiH),hk E hE he hn,map_zero,sub_zero]
    obtain ⟨G,hG⟩ := ih hKH _ (h.diff hc hiH) hk'
    refine ⟨G + fill i (restrict c {i} F),fun E hE he => ?_⟩
    rw [bd_add,Pi.add_apply,map_add,inserted hc h hiH hE he,hG E hE he,
      Pi.sub_apply,map_sub,sub_add_cancel]

/-- Exactness in every positive degree on the locus of pairwise distinct z. -/
theorem contract (hc : Valid H c) (hd : 0 < d) {F : Row n m} (h : Cycle c H d F) :
    ∃ G : Row n m, ∀ E ⊆ H, E.card = d → sub c E (bd G E) = sub c E (F E) :=
  contract_aux hc hd H (Finset.Subset.refl H) F h (fun _ hE _ hn => (hn hE).elim)

end IsoComm.V19.Cx.Symm
