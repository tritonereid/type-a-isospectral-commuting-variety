import Proof.V24SwapExtend
import Proof.V24SwapTilde
import Proof.V24SwapDerived
import Proof.V23SheafRead

/-! # Affine realization under a change of coordinates

The comparison on complexes first commutes restriction of scalars with
extension by zero to integer degrees. It then uses the affine direct
image comparison in each degree, with naturality for the differentials.
-/

noncomputable section
namespace IsoComm.V23.Swap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 115000
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

open V19.Hyper
open ComplexShape (embeddingUpNat)

variable {A B : CommRingCat.{0}} (f : A ⟶ B)

abbrev restrictComplex := (ModuleCat.restrictScalars f.hom).mapHomologicalComplex (.up ℕ)

def complexIso (K : Complex B) :
    Affine.sheafify (R:=A) ((restrictComplex f).obj K) ≅
      ((pushforward (Spec.map f)).mapHomologicalComplex _).obj
        (Affine.sheafify (R:=B) K) :=
  squareIso (ModuleCat.restrictScalars f.hom) (tilde.functor A) (tilde.functor B)
    (pushforward (Spec.map f)) (tildeIso f) K

theorem complexIso_natural {K L : Complex B} (u : K ⟶ L) :
    CommSq (Affine.onChains (R:=A) ((restrictComplex f).map u))
      (complexIso f K).hom (complexIso f L).hom
      (((pushforward (Spec.map f)).mapHomologicalComplex _).map (Affine.onChains (R:=B) u)) :=
  squareIso_natural (ModuleCat.restrictScalars f.hom) (tilde.functor A) (tilde.functor B)
    (pushforward (Spec.map f)) (tildeIso f) u

/-- Direct image on the derived category along the induced affine isomorphism. -/
def associatedIso (e : A ≅ B) (K : Complex B) :
    Affine.associated (R:=A) ((restrictComplex e.hom).obj K) ≅
      (transport (Scheme.Spec.mapIso e.op)).obj (Affine.associated (R:=B) K) :=
  Q.mapIso (complexIso e.hom K) ≪≫
    (transportIso (Scheme.Spec.mapIso e.op) (Affine.sheafify (R:=B) K)).symm

end IsoComm.V23.Swap
