import Proof.V24TautGraph

/-!
# Simultaneous interpolation with prescribed vanishing

A representative on an inserted face can be lifted through the last
restriction in a way that preserves vanishing on every further face.
This gives both the scheme-theoretic sum of ideals and the lifting
property used for exactness of the signed cube.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open Matrix

lemma place_insert {c : Labels n m} (hc : Valid D c) (i : Fin m) (k : Fin n) :
    Valid (insert i D) (merge c ∘ label i k) := by
  constructor
  · intro j hj
    by_cases hij : j = i
    · exact ⟨k,by simp [label,hij]⟩
    · simpa [label,hij] using hc.active j ((Finset.mem_insert.mp hj).resolve_left hij)
  · intro j hj
    rw [Finset.mem_insert,not_or] at hj
    simp [label,hj.1,hc.free j hj.2]

lemma interpolate_zero (a : ↥S) (x : U S) (v : Fin n → U S)
    (hv : ∀ k, (mat a *ᵥ v) k = evalZ S i k x)
    (hx : x ∈ incidence S (insert i E)) :
    synth a i v ∈ incidence S E := by
  intro c hc
  have he : (fun l => (place c).act S (v l)) = 0 := by
    apply Interpolation.injective a
    rw [mulVec_zero]
    funext k
    have h := mem_incidence.mp hx _ (place_insert hc i k)
    rw [← place_comp,place_label] at h
    change (place c).act S (evalZ S i k x) = 0 at h
    rw [← hv] at h
    simp only [mulVec,dotProduct,map_sum,map_mul,mat_base a _ _ (place c)] at h
    exact h
  rw [synth,map_sum]
  exact Finset.sum_eq_zero fun l _ => by
    rw [map_mul,show (place c).act S (v l) = 0 from congrFun he l,mul_zero]

include i in
theorem interpolate (a : ↥S) (x : U S) :
    ∃ y : U S, x - y ∈ universal S i ∧
      ∀ F, x ∈ incidence S (insert i F) → y ∈ incidence S F := by
  obtain ⟨v,hv,hr⟩ := reduce_expansion a (Expanded.all i x)
  rw [remainders_eq,← Ideal.one_eq_top,one_mul] at hr
  exact ⟨_,hr,fun _ => interpolate_zero a x v hv⟩

theorem incidence_insert (hS : S.Nonempty) :
    incidence S (insert i D) = universal S i ⊔ incidence S D := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,h⟩ := interpolate (i := i) ⟨_,hS.choose_spec⟩ x
    exact Submodule.mem_sup.mpr ⟨_,hy,y,h D hx,sub_add_cancel _ _⟩
  · rw [← single]
    exact sup_le (mono S (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      (mono S (Finset.subset_insert _ _))

theorem incidence_eq (hS : S.Nonempty) (D : Finset (Fin m)) :
    incidence S D = ⨆ i ∈ D, universal S i := by
  induction D using Finset.induction_on with
  | empty => simp [empty]
  | insert i D _ ih =>
    rw [incidence_insert hS,ih,Finset.iSup_insert]

end IsoComm.V23.Taut
