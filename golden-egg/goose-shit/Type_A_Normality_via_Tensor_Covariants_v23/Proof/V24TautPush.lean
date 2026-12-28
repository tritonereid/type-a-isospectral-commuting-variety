import Proof.V24TautToCech

/-!
# Derived pushforward of the marked family

Over the full affine target, the derived direct image of the pullback
of the simultaneous universal family is the quasicoherent sheaf of the
reduced polygraph ring placed in degree zero. The naturality statement
identifies the morphism on adding a mark before taking cohomology.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 100000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open V19.Cech.Direct V19.Cech.Nerve V19.Hyper IsoComm.V23.Affine DerivedCategory
attribute [local instance] HasDerivedCategory.standard

abbrev geometric (n : ℕ) (D : Finset (Fin m)) :=
  IsoComm.V23.Affine.push (projection n m) (orderedFamily n D)

abbrev geometricMap (n : ℕ) (h : D ⊆ E) : geometric n D ⟶ geometric n E :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (projection n m)) (orderedFamilyMap n h)

abbrev diagramPush (n : ℕ) (D : Finset (Fin m)) :=
  (applyTilde (targetRing n m)).obj (image (markedComplex n D))

def computePush (n : ℕ) (D : Finset (Fin m)) : diagramPush n D ≅ geometric n D :=
  (applyTilde (targetRing n m)).mapIso ((imageFunctor _).mapIso (toCech n D)) ≪≫
    pushIso (projection n m) (uAtlas m n).opens (injectiveResolution (orderedFamily n D))
      (uAtlas m n).covering (uAtlas m n).affine_faces

lemma compute_natural (n : ℕ) (h : D ⊆ E) :
    (applyTilde (targetRing n m)).map (imageMap (addMarks n h)) ≫ (computePush n E).hom =
      (computePush n D).hom ≫ geometricMap n h := by
  let f := orderedFamilyMap n h
  let φ : InjectiveResolution.Hom (injectiveResolution (orderedFamily n D))
      (injectiveResolution (orderedFamily n E)) f :=
    { hom := InjectiveResolution.desc f _ _
      ι_f_zero_comp_hom_f_zero := by
        rw [InjectiveResolution.desc_commutes_zero]
        simp }
  have b := pushIso_natural (projection n m) (uAtlas m n).opens
    (uAtlas m n).covering (uAtlas m n).affine_faces φ
  exact (((applyTilde (targetRing n m)).map_commSq ((imageFunctor _).map_commSq
    (toCech_natural n h))).vert_comp b).w

abbrev polygraph (n : ℕ) (D : Finset (Fin m)) : (Spec (targetRing n m)).Modules :=
  (tilde.functor (targetRing n m)).obj (faceModule n D)

abbrev polygraphMap (n : ℕ) (h : D ⊆ E) : polygraph n D ⟶ polygraph n E :=
  (tilde.functor (targetRing n m)).map (restriction n h)

abbrev tildeSingle (B : CommRingCat.{0}) :=
  (tilde.functor B).mapDerivedCategorySingleFunctor 0

def pushforward (n : ℕ) (D : Finset (Fin m)) :
    (singleFunctor _ 0).obj (polygraph n D) ≅ geometric n D :=
  (tildeSingle (targetRing n m)).symm.app
    (faceModule n D) ≪≫ (applyTilde (targetRing n m)).mapIso (transform n D) ≪≫ computePush n D

theorem pushforward_natural (n : ℕ) (h : D ⊆ E) :
    (singleFunctor _ 0).map (polygraphMap n h) ≫ (pushforward n E).hom =
      (pushforward n D).hom ≫ geometricMap n h := by
  have a := CommSq.mk ((tildeSingle (targetRing n m)).inv.naturality
    (restriction n h))
  have b := (applyTilde (targetRing n m)).map_commSq (CommSq.mk (transform_natural n h))
  exact (a.vert_comp (b.vert_comp (CommSq.mk (compute_natural n h)))).w

end IsoComm.V23.Taut
