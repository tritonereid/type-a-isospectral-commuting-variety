import Proof.V19CovReesMap
import Proof.V19CovReesClosed

/-!
# The projective embedding of an arbitrary blowup

Projective space with coordinates indexed by `ι` is the projective spectrum
of the polynomial ring with every variable in degree one. The closed
immersion obtained from the homogeneous presentation lies over Spec R.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Graded
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R ι : Type} [CommRing R] {I : Ideal R} {x : ι → R}
    (h : Ideal.span (Set.range x) = I)

abbrev space (ι R : Type) [CommRing R] : Scheme := Proj (ambient ι R)

def projection (ι R : Type) [CommRing R] : space ι R ⟶ Spec (.of R) :=
  Proj.toSpecZero (ambient ι R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (ambient ι R 0)))

def embedding : Proj (piece I) ⟶ space ι R :=
  Proj.map (gradedPres h) (irrelevant_map h)

instance closed_embedding : IsClosedImmersion (embedding h) :=
  closed_map (gradedPres h) (graded_surjective h) (irrelevant_map h)

lemma map_fromZero (s : MvPolynomial ι R) (a : R) :
    Away.map (gradedPres h) s
      (fromZeroRingHom (ambient ι R) (Submonoid.powers s) (algebraMap R (ambient ι R 0) a)) =
    fromZeroRingHom (piece I) (Submonoid.powers (gradedPres h s)) (zeroIso I a) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (gradedPres h (MvPolynomial.C a))
    (⟨gradedPres h 1, by rw [map_one]; exact one_mem _⟩ : Submonoid.powers (gradedPres h s)) =
    Localization.mk (algebraMap R (ReesRing I) a) 1
  exact congrArg₂ Localization.mk ((pres h).commutes a) (Subtype.ext (map_one (gradedPres h)))

set_option backward.isDefEq.respectTransparency false in
lemma embedding_projection : embedding h ≫ projection ι R =
    Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).toCommRingCatIso.hom := by
  refine (Proj.mapAffineOpenCover (gradedPres h) (irrelevant_map h)).openCover.hom_ext _ _ fun i => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, embedding, projection,
    Proj.awayι_comp_map_assoc _ _ i.1.property _ i.2.property, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun p => map_fromZero h i.2.val p)

end IsoComm.V19.Hilb.Rees
