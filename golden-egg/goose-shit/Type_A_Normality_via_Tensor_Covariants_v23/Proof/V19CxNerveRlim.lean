import Proof.V19CxNerveLimit
import Proof.V19CxBalancePlus
import Proof.V19CxNerveDerived
import Proof.V19DepthImage
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Čech cochains compute the actual right derived limit of section diagrams
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


open DerivedCategory Hyper
attribute [local instance] HasDerivedCategory.standard enough ext_small

abbrev limitFunctor (R : Type) [CommRing R] (t : ℕ) :
    Diagram R t ⥤ ModuleCat.{0} R := lim

instance additive (R : Type) [CommRing R] (t : ℕ) : (limitFunctor R t).Additive :=
  Functor.additive_of_iso (representation R t)

/-- Right derived sections, using the bounded-below derived functor of the ordinary limit. -/
abbrev derivedLimit (F : Diagram R t) : Hyper.D R :=
  Balance.onSingle (limitFunctor R t) F

def balancedLimit (F : Diagram R t) : image (derivedSections F) ≅ derivedLimit F :=
  let I := injectiveResolution F
  Balance.balanced R (resolution R t) I ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex (representation R t) _).app I.cochainComplex) ≪≫
    Balance.injectiveComparison (limitFunctor R t) I

variable {M : Type} [AddCommGroup M] [Module R M]
variable {X : Cover R M t} (Y : Hilb.External.Model X)

def modelLimit : image Y.complex ≅ derivedLimit (diagram Y.cube) :=
  (imageFunctor R).mapIso (comparison Y).symm ≪≫ balancedLimit _

theorem cech_derived_limit :
    Nonempty (image Y.complex ≅ derivedLimit (diagram Y.cube)) ∧
    ∀ i : ℕ, Nonempty (ModuleCat.of R (Abelian.Ext (const R t) (diagram Y.cube) i) ≅
      Y.complex.homology i) :=
  ⟨⟨modelLimit Y⟩,fun i => ⟨comparisonExt Y i⟩⟩

end IsoComm.V19.Cech.Nerve

