import Proof.V24BaseOpenLocus

/-!
# A cover of the first layer

On U₁ a point with a mixed equality has just one such equality.
Both component lists are injective there. The opens for two distinct
mixed pairs meet only on the distinct configuration locus.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open TopologicalSpace
variable {x : Point n m} {k l : Fin m} {i j : Fin n}

lemma clear_hits (h : x ∈ clear n m) : (pattern x).hits = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨i,hi⟩ := ((pattern x).mem_hits k).mp hk
  exact (mem_clear x).mp h k i hi.symm

lemma hits_isolated (h : x ∈ isolated k i) : (pattern x).hits ⊆ {k} := by
  intro l hl
  obtain ⟨j,hj⟩ := ((pattern x).mem_hits l).mp hl
  exact Finset.mem_singleton.mpr (((mem_isolated x k i).mp h l j hj.symm).1)

lemma card_isolated (h : x ∈ isolated k i) : (pattern x).hits.card ≤ 1 := by
  simpa using Finset.card_le_card (hits_isolated h)

lemma rank_hits {α : Type} [DecidableEq α] (s : Stratum n m α)
    (hz : Function.Injective s.z) (hp : Function.Injective s.p) : s.rank = s.hits.card := by
  have : s.zs.card = n := by simp [Stratum.zs,Finset.card_image_of_injective _ hz]
  rw [s.rank_split,Stratum.zfiber,this,Finset.card_image_of_injective _ hp]
  simp

theorem patch_first (k : Fin m) (i : Fin n) : patch k i ≤ Parts.U n m 1 := by
  intro x hx
  obtain ⟨h,hz,hp⟩ := (mem_patch x k i).mp hx
  change (pattern x).rank ≤ 1
  rw [rank_hits _ hz hp]
  exact card_isolated h

theorem patch_of_mixed (h : x ∈ Parts.U n m 1)
    (he : (pattern x).p k = (pattern x).z i) : x ∈ patch k i := by
  let s := pattern x
  have hr : s.rank ≤ 1 := h
  have hr' : s.swap.rank ≤ 1 := by rw [s.swap_rank]; exact hr
  have ha := s.hits_le.trans hr
  have hb := s.swap.hits_le.trans hr'
  have hk : k ∈ s.hits := (s.mem_hits _).mpr ⟨i,he.symm⟩
  have hi : i ∈ s.swap.hits := (s.swap.mem_hits _).mpr ⟨k,he⟩
  have hk' := Finset.card_pos.mpr (show s.hits.Nonempty from ⟨k,hk⟩)
  have hi' := Finset.card_pos.mpr (show s.swap.hits.Nonempty from ⟨i,hi⟩)
  refine (mem_patch x _ _).mpr ⟨(mem_isolated x _ _).mpr ?_,s.z_injective ?_,
    s.swap.z_injective ?_⟩
  · intro l j hh
    exact ⟨Finset.card_le_one_iff.mp ha ((s.mem_hits l).mpr ⟨j,hh.symm⟩) hk,
      Finset.card_le_one_iff.mp hb ((s.swap.mem_hits j).mpr ⟨l,hh⟩) hi⟩
  · have := s.hits_le
    omega
  · have := s.swap.hits_le
    omega

theorem cover (n m : ℕ) :
    Parts.U n m 1 = (Parts.U n m 1 ⊓ clear n m) ⊔ ⨆ k, ⨆ i, patch k i := by
  apply le_antisymm
  · intro x hx
    rw [Opens.mem_sup]
    by_cases he : x ∈ clear n m
    · exact Or.inl ⟨hx,he⟩
    · rw [mem_clear] at he
      push Not at he
      obtain ⟨k,i,hi⟩ := he
      exact Or.inr (Opens.mem_iSup.mpr ⟨k, Opens.mem_iSup.mpr ⟨i,patch_of_mixed hx hi⟩⟩)
  · exact sup_le inf_le_left (iSup_le fun k => iSup_le fun i => patch_first k i)

theorem overlap (hh : k ≠ l ∨ i ≠ j) :
    patch k i ⊓ patch l j ≤ Parts.U n m 0 := by
  intro x hx
  obtain ⟨h,hz,hp⟩ := (mem_patch x _ _).mp hx.1
  have h' := ((mem_patch x _ _).mp hx.2).1
  have hc : x ∈ clear n m := by
    refine (mem_clear x).mpr (fun a b e => ?_)
    obtain ⟨rfl,rfl⟩ := (mem_isolated x _ _).mp h a b e
    obtain ⟨rfl,rfl⟩ := (mem_isolated x _ _).mp h' a b e
    simp at hh
  change (pattern x).rank ≤ 0
  rw [rank_hits _ hz hp, clear_hits hc, Finset.card_empty]


end IsoComm.V23.BaseOpen
