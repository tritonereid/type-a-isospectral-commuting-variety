import Proof.V24PageStalk
import Proof.V24RingedTensor

/-! # Returning a stalk on an open subscheme to the ambient local ring -/

noncomputable section
namespace IsoComm.V23.Page
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

section
variable {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)

def cancelScalars :
    ModuleCat.extendScalars.{0} e.toRingHom ⋙ ModuleCat.restrictScalars e.toRingHom ≅
      𝟭 (ModuleCat.{0} R) :=
  let a := ModuleCat.extendRestrictScalarsAdj.{0,0,0} e.toRingHom
  let b := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  Functor.isoWhiskerRight (a.leftAdjointUniq b.symm.toAdjunction) b.functor ≪≫ b.counitIso
end

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)

def restrictStalk :
    restrictFunctor j ⋙ Support.linearStalk y ⋙ ModuleCat.restrictScalars (j.stalkMap y).hom ≅
      Support.linearStalk (j y) :=
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  Functor.isoWhiskerRight (restrictFunctorIsoPullback j)
      (Support.linearStalk y ⋙ ModuleCat.restrictScalars (j.stalkMap y).hom) ≪≫
    Functor.isoWhiskerRight (Ringed.tensorIso j y) (ModuleCat.restrictScalars (j.stalkMap y).hom) ≪≫
    Functor.isoWhiskerLeft (Support.linearStalk (j y)) (cancelScalars e)

section

variable {R : CommRingCat.{0}} (j : Y ⟶ Spec R) [IsOpenImmersion j] (y : Y)

/-- Both ring homomorphisms are isomorphisms. -/
abbrev localScalars :=
  ModuleCat.restrictScalars.{0} (j.stalkMap y).hom ⋙
    ModuleCat.restrictScalars (StructureSheaf.stalkIso R (j y)).toRingHom

def pointIso :
    restrictFunctor j ⋙ Support.linearStalk y ⋙ localScalars j y ≅
      Support.point (R:=R) (j y) :=
  Functor.isoWhiskerRight (restrictStalk j y)
    (ModuleCat.restrictScalars (StructureSheaf.stalkIso R (j y)).toRingHom)

end

end IsoComm.V23.Page
