import Proof.V23DirectMaps

/-!
# Derived sections computed by the affine Čech complex

Let a finite family cover W. Assume each nonempty intersection, taken
inside W, is affine. For a quasi-coherent sheaf, the cochain complex of
that diagram computes the sections of any injective resolution. The
comparison respects morphisms of resolutions and restriction of W.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory Cx Nerve Hyper HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 85000

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W V : X.Opens} {t : ℕ}
  (a : R →+* Γ(X, W)) (b : R →+* Γ(X, V)) (U : Fin t → X.Opens)
  {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
  (I : InjectiveResolution M)
  (hc : W ≤ iSup U) (hf : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D))
  (hc' : V ≤ iSup U) (hf' : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face V U D))

private lemma image_iso {K L : Hyper.Complex R} {u : K ⟶ L} (h : QuasiIso u) :
    IsIso (imageMap u) := by
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{0} R)
    (extendMap u ComplexShape.embeddingUpNat)).mpr ((quasiIso_extendMap_iff u _).mpr h)

def compare (hc : W ≤ iSup U)
    (hf : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D)) :
    image (cochains a U M) ≅ image (resolvedSections a I) := by
  have := image_iso (cech_quasi a U I hf)
  have := image_iso (sec_quasi a U I hc)
  exact asIso (imageMap (fromCech a U I)) ≪≫
    (asIso (imageMap (secEdge a U I).inclusion)).symm

def compareH (hc : W ≤ iSup U)
    (hf : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D)) (i : ℕ) :
    (cochains a U M).homology i ≅ (resolvedSections a I).homology i := by
  have := cech_quasi a U I hf
  have := sec_quasi a U I hc
  exact isoOfQuasiIsoAt (fromCech a U I) i ≪≫
    (isoOfQuasiIsoAt (secEdge a U I).inclusion i).symm

variable {I} {J : InjectiveResolution N} {f : M ⟶ N}

theorem compare_natural (φ : InjectiveResolution.Hom I J f) :
    CommSq (imageMap (mapDerived (sectionMap (toCube a U f))))
      (compare a U I hc hf).hom (compare a U J hc hf).hom
      (imageMap (((secFunctor a).mapHomologicalComplex _).map φ.hom)) := by
  have := image_iso (sec_quasi a U I hc)
  have := image_iso (sec_quasi a U J hc)
  exact ((imageFunctor R).map_commSq (cech_natural a U φ)).vert_comp
    (CommSq.vert_inv (g := asIso (imageMap (secEdge a U I).inclusion))
      (h := asIso (imageMap (secEdge a U J).inclusion))
      ((imageFunctor R).map_commSq (sec_natural a U φ)))

variable (I)

theorem compare_res (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    CommSq (imageMap (mapDerived (sectionMap (cubeRes a b U M k e))))
      (compare a U I hc hf).hom (compare b U I hc' hf').hom
      (imageMap ((NatTrans.mapHomologicalComplex (secMap a b k e) _).app I.cocomplex)) := by
  have := image_iso (sec_quasi a U I hc)
  have := image_iso (sec_quasi b U I hc')
  exact ((imageFunctor R).map_commSq (cech_res a b U I k e)).vert_comp
    (CommSq.vert_inv (g := asIso (imageMap (secEdge a U I).inclusion))
      (h := asIso (imageMap (secEdge b U I).inclusion))
      ((imageFunctor R).map_commSq (sec_res a b U I k e)))

theorem compareH_res (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) (i : ℕ) :
    CommSq (homologyMap (mapDerived (sectionMap (cubeRes a b U M k e))) i)
      (compareH a U I hc hf i).hom (compareH b U I hc' hf' i).hom
      (homologyMap ((NatTrans.mapHomologicalComplex (secMap a b k e) _).app I.cocomplex) i) := by
  have := sec_quasi a U I hc
  have := sec_quasi b U I hc'
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℕ) i
  exact (H.map_commSq (cech_res a b U I k e)).vert_comp
    (CommSq.vert_inv (g := isoOfQuasiIsoAt (secEdge a U I).inclusion i)
      (h := isoOfQuasiIsoAt (secEdge b U I).inclusion i)
      (H.map_commSq (sec_res a b U I k e)))

end IsoComm.V19.Cech.Direct
