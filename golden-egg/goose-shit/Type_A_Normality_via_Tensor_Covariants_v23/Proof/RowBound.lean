import Proof.RowRegular

/-!
# From regular second coordinates to the origin depth bound
-/

noncomputable section
namespace IsoComm

open RingTheory.Sequence

namespace Acyclic

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

lemma localDepth_of_regular (p : Ideal R) [p.IsPrime] (rs : List R)
    (hmem : ∀ a ∈ rs, a ∈ p) (hreg : IsWeaklyRegular M rs) :
    (rs.length : ℕ∞) ≤ localDepth p M := by
  let S := Localization.AtPrime p
  let N := LocalizedModule.AtPrime p M
  have h := hreg.of_isLocalizedModule S p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
  have h' : ∀ a ∈ rs.map (algebraMap R S), a ∈ IsLocalRing.maximalIdeal S := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr (hmem b hb)
  have := depth_of_regular (IsLocalRing.maximalIdeal S) (ModuleCat.of S N)
    (rs.map (algebraMap R S)) h' h
  rwa [List.length_map] at this

end Acyclic

namespace Chart.Row

open Acyclic Translation

variable {n r d : ℕ} {a b : Fin r}

def YRegular (n r d : ℕ) : Prop :=
  ∀ L : List (Fin n), L.Nodup → IsWeaklyRegular (generated n r d) (L.map second)

lemma depth_at_origins (p : Ideal (Coeff n)) [p.IsPrime]
    (L : List (Fin n)) (hL : ∀ i ∈ L, i ∈ origins p) (i : Fin n) (hi : i ∈ origins p)
    (hr : IsWeaklyRegular (generated n r d) (L.map second)) :
    ((L.length+1 : ℕ) : ℕ∞) ≤ localDepth p (generated n r d) := by
  have hm : ∀ a ∈ L.map second ++ [first i], a ∈ p := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact (mem_origins.mp (hL j hj)).2
    · rw [List.mem_singleton] at h
      exact h.symm ▸ (mem_origins.mp hi).1
  simpa only [List.length_append,List.length_map,List.length_singleton] using
    localDepth_of_regular p _ hm (append_x _ i hr)

theorem YRegular.originDepth (h : YRegular n r d) : OriginDepth n r d := by
  intro p hp hpos
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  have he := depth_at_origins p (origins p).toList (fun _ hj => Finset.mem_toList.mp hj)
    i hi (h _ (Finset.nodup_toList _))
  rwa [Finset.length_toList] at he

theorem YRegular.small (hn : n ≤ 2) : YRegular n r d := by
  intro L hL
  have hlen : L.length ≤ 2 := hL.length_le_card.trans (by simpa)
  rcases L with _|⟨i,_|⟨j,L⟩⟩
  · exact IsWeaklyRegular.nil _ _
  · exact (isWeaklyRegular_singleton_iff _ _).mpr (regular_second i)
  have he : L = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
  subst L
  exact regular_second_pair (show i ≠ j from fun e => (List.nodup_cons.mp hL).1 (by simp [e]))

theorem products_acyclic_y (n d : ℕ) (hab : a ≠ b)
    (h : ∀ q, YRegular n (r+q) d) :
    Conclusion (products n d a b).K (products n d a b).differential (originUnion n)
      (Profile (originUnion n) countOrigins) :=
  products_acyclic_origins n d hab (fun q => (h q).originDepth)

theorem products_acyclic_small (hn : n ≤ 2) (d : ℕ) (hab : a ≠ b) :
    Conclusion (products n d a b).K (products n d a b).differential (originUnion n)
      (Profile (originUnion n) countOrigins) :=
  products_acyclic_y n d hab (fun _ => YRegular.small hn)

end Chart.Row
end IsoComm
