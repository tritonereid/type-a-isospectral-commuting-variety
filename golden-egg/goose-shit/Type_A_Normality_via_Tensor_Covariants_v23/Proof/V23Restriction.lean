import Proof.V23Tilde
import Mathlib.Topology.Sheaves.Abelian

/-! # Sections of a complex on an affine scheme -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}

abbrev FComplex (R : CommRingCat.{0}) := CochainComplex (Spec R).Modules ℕ

abbrev sec (U : (Spec R).Opens) : (Spec R).Modules ⥤ ModuleCat.{0} R :=
  modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op U)

def restrictSec (h : V ≤ U) : sec U ⟶ sec V where
  app M := (modulesSpecToSheaf.obj M).obj.map (homOfLE h).op
  naturality _ _ f := ((modulesSpecToSheaf.map f).hom.naturality (homOfLE h).op).symm

abbrev sectionsAt (K : FComplex R) (U : (Spec R).Opens) :=
  ((sec U).mapHomologicalComplex _).obj K

def restriction (K : FComplex R) (h : V ≤ U) : sectionsAt K U ⟶ sectionsAt K V :=
  (NatTrans.mapHomologicalComplex (restrictSec h) _).app K

def Localizing (K : FComplex R) : Prop :=
  ∀ (r : R) (d : ℕ), IsLocalizedModule.Away r
    (HomologicalComplex.homologyMap
      (restriction K (show basicOpen r ≤ (⊤ : (Spec R).Opens) from le_top)) d).hom

abbrev globalComplex (K : FComplex R) := sectionsAt K ⊤

abbrev tildeComplex (K : FComplex R) :=
  ((tilde.functor R).mapHomologicalComplex _).obj (globalComplex K)

def counit (K : FComplex R) : tildeComplex K ⟶ K where
  f i := (K.X i).fromTildeΓ
  comm' i j _ := ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality (K.d i j)).symm

end IsoComm.V23.Affine
