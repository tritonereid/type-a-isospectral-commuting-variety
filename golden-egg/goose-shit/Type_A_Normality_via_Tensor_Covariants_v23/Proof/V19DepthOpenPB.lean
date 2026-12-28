import Proof.V19DepthOpenMaps

/-! # The ordered affine charts are Cartesian over the invariant ones -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

open Hilb.Smooth
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma transition_iff (h : S ⊆ T) (hS : S.Nonempty) (z : Spec (.of (U S))) :
    z ∈ Set.range ((uAtlas n m).incl h) ↔
    forgetOrder S z ∈ Set.range ((bAtlas n m).incl h) := by
  let i : ↥S := ⟨hS.choose,hS.choose_spec⟩
  erw [(uAtlas n m).in_incl h i z,(bAtlas n m).in_incl h i (forgetOrder S z)]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  change _ ∉ (show PrimeSpectrum (U S) from z).asIdeal ↔
    algebraMap (A S) (U S) ((bAtlas n m).weight S i j) ∉
      (show PrimeSpectrum (U S) from z).asIdeal
  have hw : ((uAtlas n m).weight S i j : U S) =
      algebraMap (A S) (U S) ((bAtlas n m).weight S i j) := by
    apply Subtype.ext
    unfold uAtlas bAtlas ofSubrings
    dsimp only
    unfold weight
    split <;> rfl
  exact Iff.of_eq (congrArg (fun a : U S => a ∉ (show PrimeSpectrum (U S) from z).asIdeal) hw)

lemma preimage (S : Finset (Fin (count n m))) (hS : S.Nonempty) (x : ordered n m)
    (h : pr₁ n m x ∈ Set.range (baseMap S hS)) :
    x ∈ Set.range (orderedMap S hS) := by
  obtain ⟨T,hT,y,rfl⟩ := (uAtlas n m).chart_cover x
  let a : T ⊆ S ∪ T := Finset.subset_union_right
  let b : S ⊆ S ∪ T := Finset.subset_union_left
  let hh : (S ∪ T).Nonempty := hS.mono b
  have e : pr₁ n m (orderedMap T hT y) = baseMap T hT (forgetOrder T y) :=
    congrArg (fun f : Spec (.of (U T)) ⟶ base n m => f y) (orderedMap_pr₁ T hT)
  erw [e] at h
  obtain ⟨t,ht⟩ := (bAtlas n m).chart_inter hS hT _ h (Set.mem_range_self _)
  have ht' : forgetOrder T y ∈ Set.range ((bAtlas n m).incl a) := by
    refine ⟨t,?_⟩
    apply ((bAtlas n m).chartMap T hT).isOpenEmbedding.injective
    erw [← Scheme.Hom.comp_apply,(bAtlas n m).chart_comp a hT hh]
    exact ht
  obtain ⟨z,hz⟩ := (transition_iff a hT y).mpr ht'
  refine ⟨(uAtlas n m).incl b z,?_⟩
  erw [← hz]
  exact congrArg (fun f : (uAtlas n m).chart (S ∪ T) ⟶ ordered n m => f z)
    (((uAtlas n m).chart_comp b hS hh).trans ((uAtlas n m).chart_comp a hT hh).symm)

instance ordered_open (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsOpenImmersion (orderedMap S hS) := (uAtlas n m).chart_open S hS

instance base_open (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsOpenImmersion (baseMap S hS) := (bAtlas n m).chart_open S hS

theorem cartesian (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsPullback (forgetOrder S) (orderedMap S hS) (baseMap S hS) (pr₁ n m) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (orderedMap_pr₁ S hS)
  ext x
  change pr₁ n m x ∈ Set.range (baseMap S hS) ↔ x ∈ Set.range (orderedMap S hS)
  refine ⟨preimage S hS x,?_⟩
  rintro ⟨y,rfl⟩
  rw [← Scheme.Hom.comp_apply,orderedMap_pr₁]
  exact ⟨forgetOrder S y,rfl⟩

end IsoComm.V19.Hilb.Glued
