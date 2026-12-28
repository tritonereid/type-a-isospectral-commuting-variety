import Proof.V19CovChowScheme

/-!
# The reduction in Definition 3.1

The ordered scheme with both projection maps is canonically isomorphic
to the reduction of the Hilbert–Chow fibre product. The proof descends
the affine computation along the determinant cover.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Smooth
open scoped Classical
variable {n m : ℕ}

abbrev first (n m : ℕ) := pullback.fst (hilbertChow n m) (quotient n m)

variable (S : Finset (Fin (count n m))) (hS : S.Nonempty)

def compare : Spec (.of (U S)) ⟶ pullback (baseMap S hS) (first n m) :=
  pullback.lift (forgetOrder S) (orderedMap S hS ≫ joint n m)
    (by rw [Category.assoc,first,joint_fst,orderedMap_pr₁])

lemma compare_cartesian :
    IsPullback (orderedMap S hS) (compare S hS) (joint n m) (pullback.snd _ _) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback (baseMap S hS) (first n m)).flip
  · rw [compare,pullback.lift_fst,first,joint_fst]
    exact (cartesian S hS).flip
  · exact (pullback.lift_snd _ _ _).symm

def productIso :
    pullback (baseMap S hS) (first n m) ≅ pullback (cycle S) (quotient n m) :=
  pullbackRightPullbackFstIso _ _ _ ≪≫ pullback.congrHom (baseMap_hilbertChow S hS) rfl

lemma compare_productIso :
    compare S hS ≫ (productIso S hS).hom = jointLocal S := by
  apply pullback.hom_ext
  · rw [jointLocal_fst,productIso,Iso.trans_hom,Category.assoc,Category.assoc,
      pullback.congrHom_hom,pullback.lift_fst,Category.comp_id,pullbackRightPullbackFstIso_hom_fst,
      compare,pullback.lift_fst]
  · rw [jointLocal_snd,productIso,Iso.trans_hom,Category.assoc,Category.assoc,
      pullback.congrHom_hom,pullback.lift_snd,Category.comp_id,pullbackRightPullbackFstIso_hom_snd,
      compare,pullback.lift_snd_assoc,Category.assoc,joint_snd,orderedMap_pr₂]

theorem joint_of_charts (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (h : ∀ (T : Finset (Fin (count n m))), T.Nonempty → P (jointLocal T)) :
    P (joint n m) := by
  apply IsZariskiLocalAtTarget.of_openCover ((baseCover n m).pullback₂ (first n m))
  intro i
  let j : Patch (count n m) := Opposite.unop i
  change P (pullback.snd (joint n m) (pullback.snd (baseMap j.val j.property) (first n m)))
  let c := compare_cartesian j.val j.property
  rw [← c.isoPullback_inv_snd,P.cancel_left_of_respectsIso,
    ← P.cancel_right_of_respectsIso _ (productIso j.val j.property).hom,compare_productIso]
  exact h j.val j.property

instance joint_closed (n m : ℕ) : IsClosedImmersion (joint n m) :=
  joint_of_charts (@IsClosedImmersion) jointLocal_closed

instance joint_surjective (n m : ℕ) : Surjective (joint n m) :=
  joint_of_charts (@Surjective) jointLocal_surjective

instance ordered_reduced (n m : ℕ) : AlgebraicGeometry.IsReduced (ordered n m) := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ (orderedCover n m)).mpr
  intro i
  let j : Patch (count n m) := Opposite.unop i
  change AlgebraicGeometry.IsReduced (Spec (.of (U j.val)))
  infer_instance

def isospectralIso (n m : ℕ) : ordered n m ≅ (product n m).nilradical.subscheme :=
  Symmetric.reducedIso (joint n m)

@[reassoc] theorem isospectralIso_ι (n m : ℕ) :
    (isospectralIso n m).hom ≫ (product n m).nilradical.subschemeι = joint n m :=
  Symmetric.reducedIso_ι _

theorem isospectralIso_pr₁ (n m : ℕ) :
    (isospectralIso n m).hom ≫ (product n m).nilradical.subschemeι ≫ pullback.fst _ _ =
      pr₁ n m := by rw [isospectralIso_ι_assoc,joint_fst]

theorem isospectralIso_pr₂ (n m : ℕ) :
    (isospectralIso n m).hom ≫ (product n m).nilradical.subschemeι ≫ pullback.snd _ _ =
      pr₂ n m := by rw [isospectralIso_ι_assoc,joint_snd]

end IsoComm.V19.Hilb.Glued
