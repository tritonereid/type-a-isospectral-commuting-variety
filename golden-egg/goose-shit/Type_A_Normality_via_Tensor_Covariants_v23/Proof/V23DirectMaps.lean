import Proof.V23DirectAugment
import Proof.V19CxNerveRlimNatural

/-!
# Naturality of the augmentations

We check the squares already at the level of complexes, both for maps
of resolutions and for restriction of the ambient open.
-/
noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory Cx Nerve
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 85000

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W V : X.Opens} {t : ℕ}
  (a : R →+* Γ(X, W)) (b : R →+* Γ(X, V)) (U : Fin t → X.Opens)
  {M N : X.Modules} {f : M ⟶ N} {I : InjectiveResolution M} {J : InjectiveResolution N}
  (φ : InjectiveResolution.Hom I J f)

def gridMap : Grid.Map (grid a U I) (grid a U J) where
  app i j := (toCube a U (φ.hom.f j)).degree (i+1)
  hor i j := (toCube a U (φ.hom.f j)).comm (i+1)
  ver i j (x : (cube a U (I.cocomplex.X j)).Term (i+1)) := by
    change (-1:R)^i • (toCube a U (J.cocomplex.d j (j+1))).degree (i+1)
      ((toCube a U (φ.hom.f j)).degree (i+1) x) = (toCube a U (φ.hom.f (j+1))).degree (i+1)
        ((-1:R)^i • (toCube a U (I.cocomplex.d j (j+1))).degree (i+1) x)
    rw [map_smul,act_comp,act_comp,φ.hom.comm]

variable (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r)

lemma restrict_act (f : M ⟶ N) (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r)
    (i : ℕ) (x : (cube a U M).Term i) :
    (toCube b U f).degree i ((cubeRes a b U M k e).degree i x) =
      (cubeRes a b U N k e).degree i ((toCube a U f).degree i x) :=
  funext fun D => (raw_hom f (face_le U k D.val) (x D)).symm

def gridRes (I : InjectiveResolution M) (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    Grid.Map (grid a U I) (grid b U I) where
  app i j := (cubeRes a b U (I.cocomplex.X j) k e).degree (i+1)
  hor i j := (cubeRes a b U (I.cocomplex.X j) k e).comm (i+1)
  ver i j (x : (cube a U (I.cocomplex.X j)).Term (i+1)) := by
    change (-1:R)^i • (toCube b U (I.cocomplex.d j (j+1))).degree (i+1)
      ((cubeRes a b U _ k e).degree (i+1) x) = (cubeRes a b U _ k e).degree (i+1)
        ((-1:R)^i • (toCube a U (I.cocomplex.d j (j+1))).degree (i+1) x)
    rw [map_smul,restrict_act]

lemma sec_natural :
    CommSq (((secFunctor a).mapHomologicalComplex _).map φ.hom)
      (secEdge a U I).inclusion (secEdge a U J).inclusion (gridMap a U φ).totalMap := by
  apply Grid.Edge.natural
  intro j (x : space (I.cocomplex.X j) a)
  let g := φ.hom.f j
  change (cube a U _).d 0 (aug a U _ (act g a x)) =
    (toCube a U g).degree 1 ((cube a U _).d 0 (aug a U _ x))
  rw [← Cube.Hom.comm,aug_map]

lemma sec_res (I : InjectiveResolution M) (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    CommSq ((NatTrans.mapHomologicalComplex (secMap a b k e) _).app I.cocomplex)
      (secEdge a U I).inclusion (secEdge b U I).inclusion (gridRes a b U I k e).totalMap := by
  apply Grid.Edge.natural
  intro j (x : space (I.cocomplex.X j) a)
  let Z := I.cocomplex.X j
  change (cube b U Z).d 0 (aug b U Z (res Z k e x)) =
    (cubeRes a b U Z k e).degree 1 ((cube a U Z).d 0 (aug a U Z x))
  rw [← Cube.Hom.comm]
  apply congrArg
  funext D
  exact (raw_raw Z k (show face V U D.val ≤ V from inf_le_left) x).trans
    (raw_raw Z inf_le_left (face_le U k D.val) x).symm

lemma cech_natural : CommSq (mapDerived (sectionMap (toCube a U f)))
    (fromCech a U I) (fromCech a U J) (gridMap a U φ).totalMap := by
  refine CommSq.vert_comp ?_ (gridMap a U φ).swap_natural
  apply Grid.Edge.natural
  intro i x
  let z := sectionEquiv (cube a U M) i x
  change (toCube a U (J.ι.f 0)).degree (i+1) ((toCube a U f).degree (i+1) z) =
    (toCube a U (φ.hom.f 0)).degree (i+1) ((toCube a U (I.ι.f 0)).degree (i+1) z)
  have h : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ J.ι.f 0 := φ.ι_f_zero_comp_hom_f_zero
  exact congrArg (fun g : M ⟶ J.cocomplex.X 0 => (toCube a U g).degree (i+1) z) h.symm

lemma cech_res (I : InjectiveResolution M) (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    CommSq (mapDerived (sectionMap (cubeRes a b U M k e)))
      (fromCech a U I) (fromCech b U I) (gridRes a b U I k e).totalMap := by
  refine CommSq.vert_comp ?_ (gridRes a b U I k e).swap_natural
  apply Grid.Edge.natural
  intro i x
  exact restrict_act a b U (I.ι.f 0) k e (i+1) (sectionEquiv (cube a U M) i x)

end IsoComm.V19.Cech.Direct
