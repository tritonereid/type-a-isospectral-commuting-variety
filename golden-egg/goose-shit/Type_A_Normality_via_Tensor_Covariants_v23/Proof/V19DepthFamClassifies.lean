import Proof.V19DepthFamSchemeGlue

/-! # Recognizing a plane family by pullback to the affine charts -/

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

/-- The test map classifies this family if every affine chart pullback
identifies the ideal and both collections of spectator sections. -/
def Classifies (F : Points n m T) (P : Family n T) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [Algebra ℂ B] (g : T →ₐ[ℂ] B)
    {S : Finset (Fin (count n m))} (a : ↥S) (f : A S →ₐ[ℂ] B),
    pull F g = chart a f → P.push g = value a f

lemma chart_classifies (a : ↥S) (f : A S →ₐ[ℂ] T) :
    Classifies (chart a f) (value a f) := by
  intro B _ _ g W b t h
  rw [chart_pull] at h
  rw [value_push]
  exact (chart_eq a b _ t).mp h

namespace Classifies
variable {F G : Points n m T} {P Q : Family n T}

lemma natural (h : Classifies F P) (g : T →ₐ[ℂ] B) :
    Classifies (pull F g) (P.push g) := by
  intro D _ _ k S a f hf
  rw [pull_comp] at hf
  rw [Family.push_comp]
  exact h _ a f hf

lemma value_of (h : Classifies F P) (a : ↥S) (f : A S →ₐ[ℂ] T)
    (he : F = chart a f) : P = value a f := by
  simpa only [Family.push_id] using h (AlgHom.id ℂ T) a f ((pull_id F).trans he)

lemma chart_of (h : Classifies F P) (a : ↥S) (f : A S →ₐ[ℂ] T)
    (he : P = value a f) : F = chart a f := by
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  apply points_ext hs
  intro i
  obtain ⟨W,b,g,hg⟩ := hc i
  have e := h (localMap i.val) b g hg.symm
  rw [he,value_push] at e
  rw [chart_pull,← hg]
  exact (chart_eq b a g _).mpr e.symm

lemma unique_data (h : Classifies F P) (g : Classifies F Q) : P = Q := by
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  apply Family.local_ext hs
  intro i
  obtain ⟨W,b,f,hf⟩ := hc i
  exact (h _ b f hf.symm).trans (g _ b f hf.symm).symm

lemma unique_point (h : Classifies F P) (g : Classifies G P) : F = G := by
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  apply points_ext hs
  intro i
  obtain ⟨W,b,f,hf⟩ := hc i
  exact hf.symm.trans (chart_of (g.natural (localMap i.val)) b f (h _ b f hf.symm)).symm

lemma good (h : Classifies F P) : P.Good m := by
  apply Family.Locally.good
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨S,a,f,hf⟩ := hc i
  exact ⟨S,a,f,h _ a f hf.symm⟩

lemma of_cover {s : Set T} (hs : Ideal.span s = ⊤)
    (h : ∀ i : s, Classifies (pull F (localMap i.val)) (P.push (localMap i.val))) :
    Classifies F P := by
  intro B _ _ g S a f hf
  apply Family.local_ext (span_map hs g)
  rintro ⟨_,i,hi,rfl⟩
  have e := natural (h ⟨i,hi⟩) (away i g)
  rw [pull_comp,Family.push_comp,away_comp,← pull_comp,← Family.push_comp,hf,chart_pull] at e
  rw [value_push]
  exact e.value_of _ _ rfl

end Classifies
end Global
end IsoComm.V19.Hilb.Frame

