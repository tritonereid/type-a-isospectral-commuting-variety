import Proof.V23PushforwardCech
import Proof.V19DepthOpenDesc

/-! # The singleton charts recover every nonempty intersection -/
noncomputable section
namespace IsoComm.V19.Hilb.Glued.Atlas
open AlgebraicGeometry CategoryTheory Cech.Direct
open scoped Classical
variable {d : ℕ} (C : Atlas d)

abbrev opens (i : Fin d) : C.scheme.Opens :=
  (C.chartMap {i} (Finset.singleton_nonempty i)).opensRange

lemma range_le {S T : Finset (Fin d)} (h : S ⊆ T) (hs : S.Nonempty) (ht : T.Nonempty) :
    (C.chartMap T ht).opensRange ≤ (C.chartMap S hs).opensRange := by
  rintro _ ⟨x,rfl⟩
  exact ⟨C.incl h x, by rw [← Scheme.Hom.comp_apply, chart_comp C h hs ht]⟩

theorem covering : (⊤ : C.scheme.Opens) ≤ iSup C.opens := by
  intro x _
  obtain ⟨S,hS,h⟩ := C.chart_cover x
  obtain ⟨i,hi⟩ := hS
  exact (le_iSup C.opens i) (C.range_le (Finset.singleton_subset_iff.mpr hi)
    (Finset.singleton_nonempty i) ⟨i,hi⟩ h)

theorem face_range (S : Finset (Fin d)) (hs : S.Nonempty) :
    face ⊤ C.opens S = (C.chartMap S hs).opensRange := by
  apply le_antisymm
  · intro x hx
    induction S using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert i S _ ih =>
      rw [face_insert] at hx
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact hx.1
      · have h := C.chart_inter (Finset.singleton_nonempty i) hS x hx.1 (ih hS hx.2)
        exact C.range_le (show insert i S ⊆ {i} ∪ S by simp) hs
          ((Finset.singleton_nonempty i).mono Finset.subset_union_left) h
  · exact le_inf le_top (Finset.le_inf fun i hi =>
      C.range_le (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i) hs)

theorem face_chart (S : Finset (Fin d)) (hs : S.Nonempty) :
    face ⊤ C.opens S = C.chartMap S hs ''ᵁ ⊤ := by
  rw [C.face_range S hs]
  simp

theorem affine_faces : affineFaces ⊤ C.opens := by
  intro S hs
  rw [C.face_range S hs]
  exact isAffineOpen_opensRange (C.chartMap S hs)

end IsoComm.V19.Hilb.Glued.Atlas
