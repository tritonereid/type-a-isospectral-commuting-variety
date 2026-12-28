import Proof.V19DepthStratum

/-!
# The numerical estimates in §4

The multiplicity formula expresses fiber dimension as the sum over distinct
support points of (multiplicity minus one). We retain the set of all repeated
indices, rather than only the support, when counting potentially proper ideals.
-/

noncomputable section
namespace IsoComm.V19.Stratum
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

theorem fiber_formula :
    (∑ y ∈ s.ps, ((Finset.univ.filter (fun k => s.p k = y)).card - 1)) = s.pfiber := by
  have hf : ∀ y ∈ s.ps, 1 ≤ (Finset.univ.filter (fun k => s.p k = y)).card := by
    intro y hy
    obtain ⟨k,rfl⟩ := (s.mem_ps y).mp hy
    exact Finset.card_pos.mpr ⟨k,by simp⟩
  rw [Finset.sum_tsub_distrib _ hf,Finset.sum_const,smul_eq_mul,mul_one,pfiber]
  congr 1
  simpa [ps] using
    (Finset.card_eq_sum_card_image (s := Finset.univ) (f := s.p)).symm

lemma zfiber_zero (h : Function.Injective s.z) : s.zfiber = 0 := by
  simp [zfiber,zs,Finset.card_image_of_injective _ h]

lemma swap_fiber : s.swap.pfiber = s.zfiber := rfl

lemma fiber_max (h : ∃ k i, s.p k = s.z i) (he : s.pfiber + 1 = s.rank) :
    s.swap.hits.card = 1 ∧ Function.Injective s.z := by
  obtain ⟨k,i,hki⟩ := h
  have hp := s.swap.hits_pos ⟨i,k,hki.symm⟩
  have hi := s.inequality7
  have hc : s.swap.hits.card = 1 := by omega
  refine ⟨hc,?_⟩
  have hsplit := s.swap.rank_split
  rw [swap_rank,show s.swap.zfiber = s.pfiber from rfl] at hsplit
  have hl : (s.swap.hitsᶜ.image s.z).card ≤ s.swap.hitsᶜ.card := Finset.card_image_le
  have hI : Set.InjOn s.z ↑s.swap.hitsᶜ := by
    change s.rank = s.swap.hits.card + s.pfiber +
      (s.swap.hitsᶜ.card - (s.swap.hitsᶜ.image s.z).card) at hsplit
    exact Finset.card_image_iff.mp (by omega)
  intro a b hab
  have hmem : a ∈ s.swap.hits ↔ b ∈ s.swap.hits := by
    simp only [mem_hits,swap,hab]
  by_cases ha : a ∈ s.swap.hits
  · have hb := hmem.mp ha
    obtain ⟨l,hl⟩ := Finset.card_eq_one.mp hc
    rw [hl,Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  exact hI (Finset.mem_compl.mpr ha) (Finset.mem_compl.mpr (mt hmem.mpr ha)) hab

lemma fiber_cases (h : ∃ k i, s.p k = s.z i) :
    s.pfiber + 1 < s.rank ∨
      (s.pfiber + 1 = s.rank ∧ s.swap.hits.card = 1 ∧ Function.Injective s.z) := by
  rcases (Nat.add_one_le_of_lt (s.fiber_lt h)).lt_or_eq with ha|ha
  · exact .inl ha
  · exact .inr ⟨ha,s.fiber_max h ha⟩

theorem depth_estimate (q c : ℕ) (hq : q ≤ s.swap.hits.card) (hc : 2*s.rank ≤ c + s.pfiber) :
    s.rank ≤ c - q := by
  have h := s.inequality7
  omega

theorem forget (D : Finset (Fin m)) (hd : D ⊆ s.hits) :
    s.zs ∪ (Dᶜ.image s.p) = s.points := by
  ext x
  simp only [points,Finset.mem_union,Finset.mem_image,Finset.mem_compl,mem_ps]
  constructor
  · rintro (h|⟨k,_,hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k,hk⟩
  · rintro (h|⟨k,rfl⟩)
    · exact Or.inl h
    by_cases hk : k ∈ D
    · exact Or.inl ((s.mem_zs _).mpr ((s.mem_hits _).mp (hd hk)))
    exact Or.inr ⟨k,hk,rfl⟩

theorem forget_rank (D : Finset (Fin m)) (hd : D ⊆ s.hits) :
    n + Dᶜ.card - (s.zs ∪ (Dᶜ.image s.p)).card = s.rank - D.card := by
  rw [s.forget D hd,rank]
  have he : D.card + Dᶜ.card = m := by simp
  omega

end IsoComm.V19.Stratum
