import Proof.V19DepthRank

/-!
# Independent equations after forgetting degree-one output slots

Choose one representative of each z value, then representatives among the
remaining p values outside the z support. Every other coordinate has an
anchor in those two lists. This gives a forest of height one, so all
corresponding differences can be used simultaneously as parameters.
-/

noncomputable section
namespace IsoComm.V19.Stratum
variable {n m : ℕ} {α : Type*} [DecidableEq α]

structure Frame (s : Stratum n m α) (D : Finset (Fin m)) where
  U : Finset (Fin n)
  V : Finset (↥Dᶜ)
  rz : Fin n → Fin n
  rp : ↥Dᶜ → (Fin n ⊕ ↥Dᶜ)
  rz_valid : ∀ i ∈ U, rz i ∉ U ∧ s.z (rz i) = s.z i
  rp_valid : ∀ k ∈ V, match rp k with
    | Sum.inl i => s.z i = s.p k
    | Sum.inr l => l ∉ V ∧ s.p l = s.p k
  count_z : U.card = s.zfiber
  count : s.rank = D.card + U.card + V.card

variable (s : Stratum n m α) (D : Finset (Fin m))

lemma p_anchors (hd : D ⊆ s.hits) :
    ∃ V : Finset (↥Dᶜ), Set.InjOn (fun k : ↥Dᶜ => s.p k) ↑V ∧
      V.image (fun k : ↥Dᶜ => s.p k) = s.ps \ s.zs := by
  have h : Set.SurjOn (fun k : ↥Dᶜ => s.p k) Set.univ ↑(s.ps \ s.zs) := by
    intro a ha
    rw [Finset.mem_coe,← compl_image] at ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    have hk' : k ∈ Dᶜ := Finset.mem_compl.mpr (mt (@hd k) (Finset.mem_compl.mp hk))
    exact ⟨⟨k,hk'⟩,Set.mem_univ _,rfl⟩
  obtain ⟨V,_,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ h
  exact ⟨V,hi,he⟩

lemma z_anchors :
    ∃ U : Finset (Fin n), Set.InjOn s.z ↑U ∧ U.image s.z = s.zs := by
  have h : Set.SurjOn s.z Set.univ ↑s.zs := by
    intro a ha
    obtain ⟨i,rfl⟩ := (s.mem_zs _).mp ha
    exact ⟨i,Set.mem_univ _,rfl⟩
  obtain ⟨U,_,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ h
  exact ⟨U,hi,he⟩

theorem frame_exists (hd : D ⊆ s.hits) : Nonempty (s.Frame D) := by
  obtain ⟨U,hU,heU⟩ := s.z_anchors
  obtain ⟨V,hV,heV⟩ := s.p_anchors D hd
  have hz (i : Fin n) : ∃ j ∈ U, s.z j = s.z i := by
    apply Finset.mem_image.mp
    rw [heU]
    exact (s.mem_zs _).mpr ⟨i,rfl⟩
  have hp (k : ↥Dᶜ) : ∃ a : Fin n ⊕ ↥Dᶜ, match a with
      | Sum.inl i => s.z i = s.p k
      | Sum.inr l => l ∈ V ∧ s.p l = s.p k := by
    by_cases hk : s.p k ∈ s.zs
    · obtain ⟨i,h⟩ := (s.mem_zs _).mp hk
      exact ⟨.inl i,h⟩
    have hx : s.p k ∈ V.image (fun k : ↥Dᶜ => s.p k) := by
      rw [heV]
      exact Finset.mem_sdiff.mpr ⟨(s.mem_ps _).mpr ⟨k,rfl⟩,hk⟩
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hx
    exact ⟨.inr l,hl,he⟩
  choose rz hrz hz' using hz
  choose rp hrp using hp
  have hu : U.card = s.zs.card := by rw [← heU,Finset.card_image_of_injOn hU]
  have hv : V.card = (s.hitsᶜ.image s.p).card := by
    rw [compl_image,← heV,Finset.card_image_of_injOn hV]
  refine ⟨Uᶜ,Vᶜ,rz,rp,fun i _ => ⟨by simpa using hrz i,hz' i⟩,?_,?_,?_⟩
  · intro k _
    simpa using hrp k
  · rw [Finset.card_compl,Fintype.card_fin,hu,zfiber]
  · have huc : Uᶜ.card + U.card = n := by simp
    have hvc : Vᶜ.card + V.card = Dᶜ.card := by rw [Finset.card_compl_add_card,Fintype.card_coe]
    have hdc : Dᶜ.card + D.card = m := by simp
    rw [rank,s.point_split]
    omega

namespace Frame
variable {s D} (F : s.Frame D)

lemma param_count : s.rank - D.card ≤ F.U.card + 2 * F.V.card := by
  rw [F.count]
  omega

lemma param_count_strict (h : Function.Injective s.z) :
    F.U.card + 2 * F.V.card = 2 * (s.rank - D.card) := by
  rw [F.count,F.count_z,s.zfiber_zero h]
  omega
end Frame

end IsoComm.V19.Stratum
