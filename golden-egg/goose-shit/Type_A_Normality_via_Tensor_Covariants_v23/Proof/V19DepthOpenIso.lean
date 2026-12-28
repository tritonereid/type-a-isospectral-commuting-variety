import Proof.V19DepthOpenDesc
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Recognizing another realization of the same determinant charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

namespace Atlas

variable {d : ℕ} (U : Atlas d) {X : Scheme.{0}}
  (f : ∀ S : Finset (Fin d), S.Nonempty → (U.chart S ⟶ X))
  (hf : ∀ {S T : Finset (Fin d)} (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty),
    U.incl h ≫ f S hS = f T hT)
  (ho : ∀ S hS, IsOpenImmersion (f S hS))
  (hc : ∀ x : X, ∃ S, ∃ hS, x ∈ Set.range (f S hS))
  (hi : ∀ S T hS hT (x : X), x ∈ Set.range (f S hS) → x ∈ Set.range (f T hT) →
    x ∈ Set.range (f (S ∪ T) (hS.mono Finset.subset_union_left)))

def cover : X.OpenCover where
  I₀ := Patch d
  X i := U.chart i.val
  f i := f i.val i.property
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun i => ho _ _⟩
    obtain ⟨S,hS,y,e⟩ := hc x
    exact ⟨⟨S,hS⟩,y,e⟩

include hi ho

lemma of_desc {S : Finset (Fin d)} (hS : S.Nonempty)
    (x : U.scheme) (hx : U.desc f hf x ∈ Set.range (f S hS)) :
    x ∈ Set.range (U.chartMap S hS) := by
  obtain ⟨T,hT,y,rfl⟩ := U.chart_cover x
  rw [← Scheme.Hom.comp_apply,U.chart_desc] at hx
  obtain ⟨z,hz⟩ := hi S T hS hT _ hx (Set.mem_range_self _)
  have := ho T hT
  have hz' : U.incl Finset.subset_union_right z = y := by
    apply (f T hT).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hf _ hT (hS.mono Finset.subset_union_left)]
    exact hz
  refine ⟨U.incl Finset.subset_union_left z,?_⟩
  rw [← hz']
  have hh : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
  exact congrArg (fun g : U.chart (S ∪ T) ⟶ U.scheme => g z)
    ((U.chart_comp Finset.subset_union_left hS hh).trans
      (U.chart_comp Finset.subset_union_right hT hh).symm)

lemma desc_pullback (S : Finset (Fin d)) (hS : S.Nonempty) :
    IsPullback (𝟙 _) (U.chartMap S hS) (f S hS) (U.desc f hf) := by
  have := ho S hS
  apply IsOpenImmersion.isPullback _ _ _ _ (by rw [chart_desc,Category.id_comp])
  ext x
  change U.desc f hf x ∈ Set.range (f S hS) ↔ x ∈ Set.range (U.chartMap S hS)
  refine ⟨U.of_desc f hf ho hi hS x,?_⟩
  rintro ⟨y,rfl⟩
  rw [← Scheme.Hom.comp_apply,chart_desc]
  exact Set.mem_range_self _

include hc

set_option backward.isDefEq.respectTransparency.types false in
theorem desc_iso : IsIso (U.desc f hf) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (U.cover f ho hc)
  intro j
  let i : Patch d := j
  change IsIso (pullback.snd (U.desc f hf) (f i.val i.property))
  rw [← (U.desc_pullback f hf ho hi i.val i.property).flip.isoPullback_inv_snd]
  infer_instance

end Atlas
end IsoComm.V19.Hilb.Glued
