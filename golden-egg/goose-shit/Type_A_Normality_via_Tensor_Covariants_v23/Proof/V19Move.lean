import Proof.V19PrimeTest
import Proof.V19LocalCov
import Proof.V19LocalPlain

/-!
# Global support bounds

A test with support on several diagonals can be checked at prime
cyclic modules. To get a global regular sequence on a face, move its
degree-one labels to one of the z labels. The number of distinct points
can only decrease. The parameters never use these moved labels.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open MvPolynomial RingTheory.Sequence Chart.Row Depth Cx Coloring TensorProduct Hyper
open scoped Classical
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
    (D : Finset (Fin m)) (i : Fin n)

def moved : Stratum n m α where
  z := s.z
  p k := if k ∈ D then s.z i else s.p k

omit [DecidableEq α] in
lemma moved_p (k : ↥Dᶜ) : (s.moved D i).p k = s.p k :=
  ite_eq_right (Finset.mem_compl.mp k.property)

lemma moved_hits : D ⊆ (s.moved D i).hits := by
  intro k hk
  exact (mem_hits _ _).mpr ⟨i,(ite_eq_left hk).symm⟩

lemma rank_moved : s.rank ≤ (s.moved D i).rank := by
  unfold rank
  apply Nat.sub_le_sub_left
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_union_left _ h
  obtain ⟨k,rfl⟩ := (mem_ps _ _).mp h
  by_cases hk : k ∈ D
  · simp only [moved,ite_eq_left hk]
    exact Finset.mem_union_left _ ((s.mem_zs _).mpr ⟨i,rfl⟩)
  · simp only [moved,ite_eq_right hk]
    exact Finset.mem_union_right _ ((s.mem_ps _).mpr ⟨k,rfl⟩)

lemma bound_moved : s.bound D.card ≤ (s.moved D i).bound D.card := by
  have h := s.rank_moved D i
  have hz : (s.moved D i).zfiber = s.zfiber := rfl
  unfold bound
  omega

open _root_.IsoComm.V19.Stratum.Frame
theorem moved_params (F : (s.moved D i).Frame D) :
    ∀ a ∈ F.params.map (incl n D), a ∈ s.diagonal := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  rw [Finset.mem_toList] at hj
  cases j with
  | inr i =>
    have hi : i ∈ F.U := Finset.inr_mem_disjSum.mp hj
    rw [param_z F i hi,map_sub,incl_C,incl_C,rename_X,rename_X]
    exact (s.diff_Y (.inl (F.rz i)) (.inl i)).mpr (F.rz_valid i hi).2
  | inl v =>
    have hv : v ∈ F.Pvars := Finset.inl_mem_disjSum.mp hj
    rw [param_p F v hv,map_sub,incl_X]
    cases v with
    | inl k =>
      have hr := F.rp_valid k (Finset.inl_mem_disjSum.mp hv)
      cases he : F.rp k with
      | inl i =>
        rw [he] at hr
        simp only [Ppivot,he,incl_C,rename_X]
        exact (s.diff_X (.inl i) (.inr k)).mpr (by simpa only [moved_p] using! hr)
      | inr l =>
        rw [he] at hr
        simp only [Ppivot,he,incl_X]
        exact (s.diff_X (.inr l) (.inr k)).mpr (by simpa only [moved_p] using! hr.2)
    | inr k =>
      have hr := F.rp_valid k (Finset.inr_mem_disjSum.mp hv)
      cases he : F.rp k with
      | inl i =>
        rw [he] at hr
        simp only [Ppivot,he,incl_C,rename_X]
        exact (s.diff_Y (.inl i) (.inr k)).mpr (by simpa only [moved_p] using! hr)
      | inr l =>
        rw [he] at hr
        simp only [Ppivot,he,incl_X]
        exact (s.diff_Y (.inr l) (.inr k)).mpr (by simpa only [moved_p] using! hr.2)

variable [NeZero n]

theorem face_global (P : Ideal (TestPoly n m)) (hp : s.diagonal ≤ P) :
    (s.bound D.card : ℕ∞) ≤ P.depth (ModuleCat.of _ (Face n D)) := by
  obtain ⟨F⟩ := (s.moved D 0).frame_exists D (s.moved_hits D 0)
  have := cov_flat n D.card
  have hreg : IsWeaklyRegular (Face n D) F.params :=
    ((decomp (D:=D) (cov_generated n D.card)).isWeaklyRegular_congr F.params).mpr
      (regular_pi _ (F.params_regular (cov n D.card)))
  have ht : IsWeaklyRegular (Face n D) (F.params.map (incl n D)) :=
    regular_transport (AddEquiv.refl (Face n D)) (incl n D) (fun a x => by exact free_smul a x) hreg
  have hb := Acyclic.depth_of_regular P (ModuleCat.of _ (Face n D)) _
    (fun a ha => hp (s.moved_params D 0 F a ha)) ht
  rw [List.length_map,Frame.length_bound] at hb
  exact le_trans (Nat.cast_le.mpr (s.bound_moved D 0)) hb

theorem term_global (P : Ideal (TestPoly n m)) (hp : s.diagonal ≤ P) (d : ℕ) :
    (s.bound d : ℕ∞) ≤ P.depth (ModuleCat.of _ (term n m d)) := by
  let f (E : Cell m d) : term n m d →ₗ[TestPoly n m] Face n E.val := LinearMap.proj E
  let g (E : Cell m d) : Face n E.val →ₗ[TestPoly n m] term n m d :=
    LinearMap.single _ (fun D : Cell m d => Face n D.val) E
  refine sum_depth P f g ?_ ?_
  · apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact Finset.univ_sum_single x
  · intro E
    have h := s.face_global E.val P hp
    rwa [E.property] at h

end IsoComm.V19.Stratum

