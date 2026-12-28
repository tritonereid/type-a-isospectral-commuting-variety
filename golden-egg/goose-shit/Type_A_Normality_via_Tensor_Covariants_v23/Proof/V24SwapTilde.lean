import Proof.V19DepthModPull

/-! # Restriction of scalars and affine direct image

The comparison is natural in the module. It uses the counit of the affine
adjunction and the fact that affine direct image preserves the localizing
property of a module sheaf.
-/

noncomputable section
namespace IsoComm.V23.Swap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 115000

variable {A B : CommRingCat.{0}} (f : A ⟶ B)

def globalIso :
    ModuleCat.restrictScalars f.hom ≅
      (tilde.functor B ⋙ pushforward (Spec.map f)) ⋙ moduleSpecΓFunctor :=
  (Functor.leftUnitor _).symm ≪≫
    isoWhiskerRight (tilde.toTildeΓNatIso (R:=B)) (ModuleCat.restrictScalars f.hom) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (V19.Hilb.Affine.pushIso f).symm ≪≫
    (Functor.associator _ _ _).symm

def affineCounit :
    ((tilde.functor B ⋙ pushforward (Spec.map f)) ⋙ moduleSpecΓFunctor) ⋙
      tilde.functor A ≅ tilde.functor B ⋙ pushforward (Spec.map f) := by
  let F := tilde.functor B ⋙ pushforward (Spec.map f)
  have : ∀ M : ModuleCat B, IsIso (F.obj M).fromTildeΓ :=
    fun M => isIso_fromTildeΓ_pushforward f (tilde M)
  exact NatIso.ofComponents (fun M => asIso (F.obj M).fromTildeΓ)
    (fun g => (fromTildeΓNatTrans (R:=A)).naturality (F.map g))

/-- Sheafification commutes with affine direct image after restricting scalars. -/
def tildeIso :
    ModuleCat.restrictScalars f.hom ⋙ tilde.functor A ≅
      tilde.functor B ⋙ pushforward (Spec.map f) :=
  isoWhiskerRight (globalIso f) (tilde.functor A) ≪≫ affineCounit f

end IsoComm.V23.Swap
