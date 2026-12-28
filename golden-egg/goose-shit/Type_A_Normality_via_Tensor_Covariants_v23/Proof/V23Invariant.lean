import Proof.V23Symmetric
import Proof.V19DepthProposition51

/-! # Both invariant identifications of Lemma 3.6 -/

noncomputable section
namespace IsoComm.V23
open V19 V19.Hilb V19.Cx V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard

section
variable {A : Type} [CommRing A] [IsNoetherianRing A]
  {X Y : D A} {d : ℕ}
  (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
include h

omit [IsNoetherianRing A] in
lemma homology_inj (j : ℤ) :
    Function.Injective ((homologyFunctor _ j).map i).hom := by
  intro x y hxy
  have h' : (homologyFunctor _ j).map i ≫ (homologyFunctor _ j).map r = 𝟙 _ := by
    rw [← Functor.map_comp,h,CategoryTheory.Functor.map_id]
  have hxy' := congrArg ((homologyFunctor _ j).map r) hxy
  change ((homologyFunctor _ j).map i ≫ (homologyFunctor _ j).map r) x =
    ((homologyFunctor _ j).map i ≫ (homologyFunctor _ j).map r) y at hxy'
  rwa [h'] at hxy'

omit [IsNoetherianRing A] in
lemma retract_zero (j : ℤ) (H : IsZero ((homologyFunctor _ j).obj Y)) :
    IsZero ((homologyFunctor _ j).obj X) := by
  have := ModuleCat.isZero_iff_subsingleton.mp H
  exact ModuleCat.isZero_iff_subsingleton.mpr (homology_inj i r h j).subsingleton

theorem retract_coherent (H : BoundedCoherent Y d) : BoundedCoherent X d := by
  refine ⟨(isGE_iff _ _).mpr fun j hj => retract_zero i r h j
    ((isGE_iff _ _).mp H.1 j hj), (isLE_iff _ _).mpr fun j hj =>
    retract_zero i r h j ((isLE_iff _ _).mp H.2.1 j hj), fun j => ?_⟩
  have := H.2.2 j
  have := Module.Finite.of_injective _ (homology_inj i r h j)
  exact Module.finitePresentation_of_finite _ _
end

variable {n m : ℕ}

lemma plain_retract (m : ℕ) (J : Finset (Fin n)) :
    imageMap (Cech.cochainMap (liftOne m J)) ≫ imageMap (Cech.cochainMap (atOne m J)) =
      𝟙 (image (plain m J).complex) := by
  rw [← imageMap_comp,← imageMap_id]
  congr 1
  apply HomologicalComplex.Hom.ext
  funext k
  exact ModuleCat.hom_ext (LinearMap.ext (Hilb.right_inverse (k+1)))

theorem plain_coherent (n m : ℕ) :
    BoundedCoherent (image (plain m (Finset.univ : Finset (Fin n))).complex) m :=
  retract_coherent _ _ (plain_retract m _) (Hilb.proposition51.{0} n m).2.1

/-- The invariant complex on the dual Procesi side is already
isomorphic to the first transform at the level of complexes. -/
def firstIso (n m : ℕ) :
    image (fixedComplex m (Finset.univ : Finset (Fin n))) ≅
      image (plain m (Finset.univ : Finset (Fin n))).complex :=
  (imageFunctor _).mapIso (invariantIso m _)

/-- Lemma 3.6. The last transform uses the ring isomorphism interchanging
the two families of points. Both identifications are bounded coherent. -/
theorem lemma36 (n m : ℕ) [NeZero n] :
    Nonempty (image (fixedComplex m (Finset.univ : Finset (Fin n))) ≅
      image (plain m (Finset.univ : Finset (Fin n))).complex) ∧
    Nonempty (image (fixedCube n m).complex ≅ image (Symmetric.G n m)) ∧
    BoundedCoherent (image (plain m (Finset.univ : Finset (Fin n))).complex) m ∧
    BoundedCoherent (image (Symmetric.G n m)) m :=
  ⟨⟨firstIso n m⟩,⟨Symmetric.fromFixed n m⟩,plain_coherent n m,Symmetric.coherent n m⟩

end IsoComm.V23
