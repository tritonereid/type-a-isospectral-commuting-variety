import Proof.V23LocalSupportStalk
import Proof.V23LocalSupportExact
import Proof.V23LocalSupportTransfer
import Proof.V23SupportedGerm
import Proof.V23ExtendInj
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.LocalProperties.Injective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # A stalk of the sheaf kernel is the primary component, naturally in the module -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat
open scoped IsoComm.V23.Affine
open V19.Cech.Direct TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{0}} (x : X) (V : X.Opens)

instance linearStalk_limits : PreservesFiniteLimits (linearStalk x) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance linearStalk_colimits : PreservesFiniteColimits (linearStalk x) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

theorem flasque_resolutions [NoetherianSpace X] :
    Coresolving Flasque (supported V) where
  inj F _ := injective_flasque F
  quotient _ := flasque_quotient
  exact _ := supported_flasque_exact V

theorem supported_unit [NoetherianSpace X] (K : CochainComplex.Plus X.Modules)
    (h : ∀ i, Flasque (K.obj.X i)) :
    IsIso ((supported V).rightDerivedFunctorPlusUnit.app K) :=
  (flasque_resolutions V).isIso_unit _ h

variable {R : CommRingCat.{0}} (J : Ideal R) (p : PrimeSpectrum R) (M : ModuleCat.{0} R)

lemma actual_germs (y : Affine.fiber p M) :
    y ∈ LinearMap.range ((point p).map (incl (apart J) (tilde M))).hom ↔
      hasSupport J M p y := by
  let K := (supported (apart J)).obj (tilde M)
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨U,hU,z,rfl⟩ := Presheaf.exists_germ_eq K.presheaf (x := p) w
    refine ⟨U,hU,(incl (apart J) (tilde M)).app U z, ?_, incl_zero _ _ U z⟩
    exact (stalk_germ (X := Spec R) p (incl (apart J) (tilde M)) U hU z).symm
  rintro ⟨U,hU,z,rfl,hz⟩
  obtain ⟨a,ha⟩ := (supported_sections (apart J) (tilde M) U z).mp hz
  refine ⟨K.presheaf.germ U p hU a,?_⟩
  exact (stalk_germ (X := Spec R) p (incl (apart J) (tilde M)) U hU a).trans
    (congrArg ((tilde M).presheaf.germ U p hU) ha)

variable [IsNoetherianRing R]

/-- The inclusion of the stalk of the categorical kernel is the inclusion
of ideal-power torsion, with its full localized scalar structure. -/
def supportedStalk :
    (point p).obj ((supported (apart J)).obj (tilde M)) ≅
      (torsion (atIdeal J p)).obj ((point p).obj (tilde M)) := by
  let u := (point p).map (incl (apart J) (tilde M))
  have h : LinearMap.range u.hom = localTorsion J M p := by
    ext y
    exact (actual_germs J p M y).trans (sections_with_support J M p y)
  exact ((LinearEquiv.ofInjective u.hom
    ((ModuleCat.mono_iff_injective u).mp inferInstance)).trans
      (LinearEquiv.ofEq _ _ h)).toModuleIso

def supportedNat :
    ((tilde.functor R) ⋙ supported (apart J)) ⋙ point p ≅
      ((tilde.functor R) ⋙ point p) ⋙ torsion (atIdeal J p) :=
  NatIso.ofComponents (fun M => supportedStalk J p M) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have h := congrArg (point p).map (supported_natural (apart J) (tilde.map f))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg (fun g => ModuleCat.Hom.hom g w) h)

lemma injective_fiber (hM : Injective M) :
    Injective ((point p).obj (tilde M)) := by
  have h : Module.Injective R M := Module.injective_module_of_injective_object R M
  rw [← Module.injective_iff_injective_object]
  exact Module.injective_of_isLocalizedModule (Rₛ := Localization.AtPrime p.asIdeal)
    (Mₛ := Affine.fiber p M) p.asIdeal.primeCompl (tilde.toStalk M p).hom

end IsoComm.V23.Support
