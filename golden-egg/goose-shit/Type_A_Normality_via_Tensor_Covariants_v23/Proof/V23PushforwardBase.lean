import Proof.V19CxSectionCube

/-! # Sections with coefficients in a fixed base ring

We use the same scalar restriction as in the cube of sections. This makes
the augmentation and its restriction to a smaller open linear over the base.
-/

noncomputable section

namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W V : X.Opens}
  (a : R →+* Γ(X, W)) (b : R →+* Γ(X, V))

def secFunctor : X.Modules ⥤ ModuleCat.{0} R where
  obj M := space M a
  map {M N} f := ModuleCat.ofHom (X := space M a) (Y := space N a) (act f a)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance : (secFunctor a).Additive where
  map_add := by intros; rfl

def secMap (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    secFunctor a ⟶ secFunctor b where
  app M := ModuleCat.ofHom (X := space M a) (Y := space M b) (res M k e)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => raw_hom f k x)

end IsoComm.V19.Cech.Direct
