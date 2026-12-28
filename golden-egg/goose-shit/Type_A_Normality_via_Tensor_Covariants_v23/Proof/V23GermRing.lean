import Proof.V23StalkMain
import Proof.V23Single
import Proof.V23Subquotient

/-! # The local ring action on the stalk of an associated sheaf -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat StructureSheaf
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}} (p : PrimeSpectrum R) (M : ModuleCat.{0} R)

@[instance_reducible] def overStalk : Module ((structurePresheafInCommRingCat R).stalk p) (fiber p M) :=
  inferInstanceAs (Module ((structurePresheafInCommRingCat R).stalk p)
    ↑(TopCat.Presheaf.stalk (X := PrimeSpectrum.Top R) (C := Ab)
      (moduleStructurePresheaf R M).presheaf p))

scoped instance locAction : Module (Localization.AtPrime p.asIdeal) (fiber p M) :=
  letI := overStalk p M
  Module.compHom _ (stalkIso R p).toRingHom

lemma stalk_scalar (r : R) (x : fiber p M) :
    algebraMap R (Localization.AtPrime p.asIdeal) r • x = r • x := by
  let := overStalk p M
  change (stalkIso R p) (algebraMap R _ r) • x = _
  rw [AlgEquiv.commutes]
  rfl

scoped instance germTower : IsScalarTower R (Localization.AtPrime p.asIdeal) (fiber p M) where
  smul_assoc r a x := by
    rw [Algebra.smul_def,mul_smul,stalk_scalar]

def localized : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[Localization.AtPrime p.asIdeal]
    fiber p M :=
  (toGerms p M).extendScalarsOfIsLocalization p.asIdeal.primeCompl _

def linear {M N : ModuleCat.{0} R} (f : M ⟶ N) :
    fiber p M →ₗ[Localization.AtPrime p.asIdeal] fiber p N :=
  (germMap p f).extendScalarsOfIsLocalization p.asIdeal.primeCompl _

lemma localized_natural {M N : ModuleCat.{0} R} (f : M ⟶ N)
    (x : LocalizedModule p.asIdeal.primeCompl M) :
    linear p f (localized p M x) =
      localized p N (LocalizedModule.map p.asIdeal.primeCompl f.hom x) :=
  toGerms_map p f x

end IsoComm.V23.Affine
