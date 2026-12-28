import Proof.V19CxNerveRlim
import Proof.V19CxBalanceSquare
import Proof.V19CxBalanceUnit
import Proof.V19CxModelMap

/-!
# Naturality of the Čech computation of the right derived limit
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


open DerivedCategory Hyper Balance
attribute [local instance] HasDerivedCategory.standard enough ext_small

variable {F G : Diagram R t}

def descend (f : F ⟶ G) : InjectiveResolution.Hom (injectiveResolution F)
    (injectiveResolution G) f where
  hom := InjectiveResolution.desc f _ _
  ι_f_zero_comp_hom_f_zero := by
    rw [InjectiveResolution.desc_commutes_zero]
    simp

abbrev mapLimit (f : F ⟶ G) : derivedLimit F ⟶ derivedLimit G :=
  singleMap (limitFunctor R t) f

abbrev mapDerived (f : F ⟶ G) : derivedSections F ⟶ derivedSections G :=
  projMap R (resolution R t).complex f

theorem balancedLimit_natural (f : F ⟶ G) :
    CommSq (imageMap (mapDerived f)) (balancedLimit F).hom (balancedLimit G).hom (mapLimit f) := by
  have a := balanced_natural R (resolution R t) (descend f)
  have b := Q.map_commSq (CommSq.mk
    ((NatIso.mapHomologicalComplex (representation R t) _).hom.naturality (descend f).hom'))
  have c := injective_natural (limitFunctor R t) (descend f)
  exact a.vert_comp (b.vert_comp c)

def sectionMap {X Y : Cube R t} (u : X.Hom Y) : diagram X ⟶ diagram Y where
  app S := ModuleCat.ofHom (u.app S.val)
  naturality _ _ e := ModuleCat.hom_ext (LinearMap.ext fun x => (u.natural (leOfHom e) x).symm)

variable {M : Type} [AddCommGroup M] [Module R M] {X : Cover R M t} (Y : Hilb.External.Model X)

lemma comparison_natural (u : X.cube.Hom X.cube) :
    CommSq (mapDerived (sectionMap (Y.map u))) (comparison Y).hom (comparison Y).hom
      (Y.chainEnd u) := by
  constructor
  ext i x
  rfl

theorem modelLimit_natural (u : X.cube.Hom X.cube) :
    imageMap (Y.chainEnd u) ≫ (modelLimit Y).hom =
      (modelLimit Y).hom ≫ mapLimit (sectionMap (Y.map u)) :=
  (((imageFunctor R).map_commSq (CommSq.vert_inv
       (g:=comparison Y) (h:=comparison Y) (comparison_natural Y u))).vert_comp
         (balancedLimit_natural (sectionMap (Y.map u)))).w

end IsoComm.V19.Cech.Nerve

