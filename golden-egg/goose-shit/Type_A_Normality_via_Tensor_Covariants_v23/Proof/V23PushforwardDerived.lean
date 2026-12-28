import Proof.V23PushforwardExtend
import Proof.V23Quasi
import Proof.V19DepthImage
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Realizing a localized complex on the affine target

If the cohomology of sections of an image complex commutes with restriction
to principal opens, its derived object is canonically the associated complex
of its global sections. Applied to an injective resolution, this recovers
the right derived pushforward, naturally for morphisms of resolutions.
-/
noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory DerivedCategory HomologicalComplex
open V19 V19.Hyper V19.Cech
open ComplexShape (embeddingUpNat)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

variable {R : CommRingCat.{0}} {K L : FComplex R}

abbrev applyTilde (R : CommRingCat.{0}) :=
  (tilde.functor R).mapDerivedCategory

abbrev globalMap (f : K ⟶ L) : globalComplex K ⟶ globalComplex L :=
  ((sec (R := R) ⊤).mapHomologicalComplex _).map f

lemma counit_natural (f : K ⟶ L) :
    CommSq (((tilde.functor R).mapHomologicalComplex _).map (globalMap f))
      (counit K) (counit L) f := by
  constructor
  ext i : 1
  exact (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality (f.f i)

def affineIso (K : FComplex R) (h : Localizing K) :
    (applyTilde R).obj (image (globalComplex K)) ≅ Q.obj (K.extend embeddingUpNat) := by
  have := quasiIso_counit K h
  exact (tilde.functor R).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (extendIso (tilde.functor R) (globalComplex K)).symm ≪≫
    asIso (Q.map (extendMap (counit K) embeddingUpNat))

theorem affineIso_natural (f : K ⟶ L) (hK : Localizing K) (hL : Localizing L) :
    CommSq ((applyTilde R).map (imageMap (globalMap f))) (affineIso K hK).hom
      (affineIso L hL).hom (Q.map (extendMap f embeddingUpNat)) := by
  have a := CommSq.mk ((tilde.functor R).mapDerivedCategoryFactors_hom_naturality
    (extendMap (globalMap f) embeddingUpNat))
  have b := Q.map_commSq (CommSq.vert_inv
    (g := extendIso (tilde.functor R) (globalComplex K))
    (h := extendIso (tilde.functor R) (globalComplex L))
    (extendIso_natural (tilde.functor R) (globalMap f)))
  have c := Q.map_commSq ((embeddingUpNat.extendFunctor _).map_commSq (counit_natural f))
  exact a.vert_comp (b.vert_comp c)

variable {X : Scheme.{0}} (p : X ⟶ Spec R)
  {M N : X.Modules} (I : InjectiveResolution M) (J : InjectiveResolution N)

abbrev imageComplex := mapped (Scheme.Modules.pushforward p) I.cocomplex

/-- The target is the value at M[0] of mathlib's right derived
functor of pushforward on the bounded-below derived category. -/
abbrev push (p : X ⟶ Spec R) (M : X.Modules) :=
  Balance.onSingle (Scheme.Modules.pushforward p) M

def imageIso (h : Localizing (imageComplex p I)) :
    (applyTilde R).obj (image (globalComplex (imageComplex p I))) ≅ push p M :=
  affineIso _ h ≪≫ Q.mapIso (extendIso (Scheme.Modules.pushforward p) I.cocomplex) ≪≫
    Balance.injectiveComparison (Scheme.Modules.pushforward p) I

variable {I J} {f : M ⟶ N}
theorem imageIso_natural (φ : InjectiveResolution.Hom I J f)
    (hI : Localizing (imageComplex p I)) (hJ : Localizing (imageComplex p J)) :
    CommSq ((applyTilde R).map (imageMap (globalMap
      (((Scheme.Modules.pushforward p).mapHomologicalComplex _).map φ.hom))))
      (imageIso p I hI).hom (imageIso p J hJ).hom
      (Balance.singleMap (Scheme.Modules.pushforward p) f) := by
  let F := Scheme.Modules.pushforward p
  have a := affineIso_natural ((F.mapHomologicalComplex _).map φ.hom) hI hJ
  have b := Q.map_commSq (extendIso_natural F φ.hom)
  have c := Balance.injective_natural F φ
  exact a.vert_comp (b.vert_comp c)

end IsoComm.V23.Affine
