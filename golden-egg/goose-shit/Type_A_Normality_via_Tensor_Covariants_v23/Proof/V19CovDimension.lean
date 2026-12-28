import Proof.V19CovIsospectral
import Proof.V19CovGeometric

/-!
# Reading the Krull dimension of a scheme on an affine atlas

Specialization coheights can be measured on any open neighbourhood.
This gives the open-cover equality without noetherianity hypotheses.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical

lemma dimension_points (X : Scheme.{0}) :
    topologicalKrullDim X = ⨆ x : X, (↑(Order.coheight x) : WithBot ℕ∞) := by
  rw [← Order.krullDim_eq_iSup_coheight]
  exact Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

lemma dimension_cover {X : Scheme.{0}} (𝒰 : X.OpenCover) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (𝒰.X i) := by
  apply le_antisymm
  · rw [dimension_points]
    apply iSup_le
    intro x
    obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
    apply le_iSup_of_le i
    rw [dimension_points]
    exact le_iSup_of_le y (le_of_eq (congrArg WithBot.some
      (coheight_eq_of_isOpenImmersion (x:=y) (𝒰.f i))))
  · exact iSup_le fun i => (𝒰.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

lemma dimension_reduction (X : Scheme.{0}) :
    topologicalKrullDim X.nilradical.subscheme = topologicalKrullDim X := by
  refine IsHomeomorph.topologicalKrullDim_eq X.nilradical.subschemeι
    (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨X.nilradical.subschemeι.isClosedEmbedding.isEmbedding,Set.range_eq_univ.mp ?_⟩)
  rw [Scheme.IdealSheafData.range_subschemeι,Scheme.support_nilradical]
  rfl

lemma dimension_spec {X : Scheme.{0}} {T : Type} [CommRing T] (e : X ≅ Spec (.of T)) :
    topologicalKrullDim X = ringKrullDim T :=
  (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim T)

end IsoComm.V19.Hilb.Glued
