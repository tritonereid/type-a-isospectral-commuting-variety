import Proof.V19DepthImageAction

/-! # Testing an equivariant obstruction by a finite trace -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {K L : Complex R}

/-- The image of the source trace, as an object of the module category. -/
abbrev rangeObj {M : ModuleCat.{0} R} (u : M ⟶ M) :=
  ModuleCat.of R (LinearMap.range u.hom)

lemma through_range {M : ModuleCat.{0} R} (u : M ⟶ M) {a : ℤ}
    (z : (singleFunctor _ a).obj M ⟶ image L)
    (h : Subsingleton ((singleFunctor _ a).obj (rangeObj u) ⟶ image L)) :
    (singleFunctor _ a).map u ≫ z = 0 := by
  let q : M ⟶ rangeObj u := ModuleCat.ofHom u.hom.rangeRestrict
  let j : rangeObj u ⟶ M := ModuleCat.ofHom (LinearMap.range u.hom).subtype
  have hu : u = q ≫ j := rfl
  have hz : (singleFunctor _ a).map j ≫ z = 0 := Subsingleton.elim _ _
  rw [hu,Functor.map_comp,Category.assoc,hz,Limits.comp_zero]

variable {ι : Type} [Fintype ι]

lemma trace_zero (s : ι → (K ⟶ K)) (t : ι → (L ⟶ L))
    {i : ℕ} {a : ℤ} (z : (singleFunctor _ a).obj (H K i) ⟶ image L)
    (h : Subsingleton ((singleFunctor _ a).obj (rangeObj (Hmap (∑ j, s j) i)) ⟶ image L))
    (hs : ∀ j, (singleFunctor _ a).map (Hmap (s j) i) ≫ z = z ≫ imageMap (t j)) :
    z ≫ imageMap (∑ j, t j) = 0 := by
  refine Eq.trans ?_ (through_range _ z h)
  simp only [Hmap,imageMap_sum,Functor.map_sum,Preadditive.comp_sum,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => (hs j).symm

lemma test_zero (s : ι → (K ⟶ K)) (t : ι → (L ⟶ L))
    (q : K ⟶ K) (q' : L ⟶ L)
    {i : ℕ} {a : ℤ} (z : (singleFunctor _ a).obj (H K i) ⟶ image L)
    (h : Subsingleton ((singleFunctor _ a).obj (rangeObj (Hmap (∑ j, s j) i)) ⟶ image L))
    (hs : ∀ j, (singleFunctor _ a).map (Hmap (s j) i) ≫ z = z ≫ imageMap (t j))
    (hq : (singleFunctor _ a).map (Hmap q i) ≫ z = z ≫ imageMap q') :
    z ≫ imageMap (q' ≫ ∑ j, t j) = 0 := by
  rw [imageMap_comp,← Category.assoc,← hq,Category.assoc,trace_zero s t z h hs,Limits.comp_zero]

end IsoComm.V19.Hyper
