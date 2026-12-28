import Proof.V19LocalH

/-! # The functor from nonnegative complexes to the derived category -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]

def imageFunctor (R : Type) [CommRing R] : Complex R ⥤ D R :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙ Q

instance : (imageFunctor R).Additive where
  map_add := by
    intro X Y f g
    change Q.map (HomologicalComplex.extendMap (f + g) _) = _
    rw [HomologicalComplex.extendMap_add,Functor.map_add]
    rfl

variable {X Y Z : Complex R}

def imageMap (f : X ⟶ Y) : image X ⟶ image Y :=
  Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)

@[simp] lemma imageMap_id (X : Complex R) : imageMap (𝟙 X) = 𝟙 (image X) :=
  (imageFunctor R).map_id X

@[simp] lemma imageMap_zero : imageMap (0 : X ⟶ Y) = 0 :=
  (imageFunctor R).map_zero X Y

@[reassoc] lemma imageMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    imageMap (f ≫ g) = imageMap f ≫ imageMap g := (imageFunctor R).map_comp f g

lemma imageMap_add (f g : X ⟶ Y) :
    imageMap (f+g) = imageMap f + imageMap g := (imageFunctor R).map_add

lemma imageMap_sum {ι : Type*} (f : ι → (X ⟶ Y)) (s : Finset ι) :
    imageMap (∑ i ∈ s, f i) = ∑ i ∈ s, imageMap (f i) := (imageFunctor R).map_sum f s

end IsoComm.V19.Hyper
