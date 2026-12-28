import Proof.V19DepthFamOverlap

/-! # Principal neighborhoods mapping into a single Hilbert chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

def OnChart (F : Points n m T) : Prop :=
  ∃ (S : Finset (Fin (count n m))) (a : ↥S) (f : A S →ₐ[ℂ] T), chart a f = F

lemma neighbor (F : Points n m T) (p : PrimeSpectrum T) :
    ∃ s ∉ p.asIdeal, OnChart (pull F (localMap s)) := by
  obtain ⟨S,hS,hp⟩ := (Glued.bAtlas n m).chart_cover (F.val p)
  let a : ↥S := ⟨_,hS.choose_spec⟩
  let j := Glued.baseMap S hS
  have hj : IsOpenImmersion j := Glued.base_open S hS
  have hU : IsOpen (F.val ⁻¹' Set.range j : Set (PrimeSpectrum T)) :=
    (j.isOpenEmbedding.isOpen_range).preimage F.val.continuous
  obtain ⟨_,⟨s,rfl⟩,hps,hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  refine ⟨s,hps,S,a,chart_of_range _ _ ?_⟩
  rintro _ ⟨x,rfl⟩
  apply hsub
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).le
    (Set.mem_range_self x)

theorem point_cover (F : Points n m T) :
    ∃ s : Set T, s.Finite ∧ Ideal.span s = ⊤ ∧ ∀ i : s, OnChart (pull F (localMap i.val)) := by
  let r := {s : T | OnChart (pull F (localMap s))}
  have hr : Ideal.span r = ⊤ := by
    by_contra h
    obtain ⟨p,hp,hsub⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨s,hs,he⟩ := neighbor F ⟨p,inferInstance⟩
    exact hs (hsub (Ideal.subset_span he))
  obtain ⟨s,hs,hsub,ht⟩ := finite_cover hr
  exact ⟨s,hs,ht,fun i => hsub i.property⟩

omit [Algebra ℂ T] in
def principal {s : Set T} (hs : Ideal.span s = ⊤) : (aff T).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of T) (fun i : s => i.val)
    (by simpa only [Subtype.range_coe] using hs)).openCover

lemma points_ext {s : Set T} (hs : Ideal.span s = ⊤) {F G : Points n m T}
    (h : ∀ i : s, pull F (localMap i.val) = pull G (localMap i.val)) : F = G := by
  apply Subtype.ext
  exact (principal hs).hom_ext _ _ (fun i => congrArg Subtype.val (h i))

end Global
end IsoComm.V19.Hilb.Frame

