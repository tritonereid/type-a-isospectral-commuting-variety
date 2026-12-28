import Proof.V23Ext

/-! # Comparison with mathlib's module-valued local cohomology -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

abbrev Ix := (ℕᵒᵖ)ᵒᵖ

theorem preserves_lift :
    PreservesColimitsOfShape Ix (ModuleCat.uliftFunctor.{1,0} R) := by
  let := preserves (R := R)
  let : ReflectsColimitsOfShape Ix (forget (ModuleCat.{1} R)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  let : PreservesColimitsOfShape Ix
      (ModuleCat.uliftFunctor.{1,0} R ⋙ forget (ModuleCat.{1} R)) :=
    preservesColimitsOfShape_of_natIso (ModuleCat.uliftFunctorForgetIso.{1,0,0} R).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{1} R))

variable (J : Ideal R) (M : ModuleCat.{0} R) (i : ℕ)

abbrev extSystem := diagram (idealPowersDiagram J) i ⋙
  (evaluation (ModuleCat.{0} R) (ModuleCat.{0} R)).obj M

def component (k : Ix) : (system J i (Q.obj (single 0 M))).obj k ≅
    (ModuleCat.uliftFunctor.{1,0} R).obj ((extSystem J M i).obj k) :=
  ((extTest (thick J k) M i).trans ULift.moduleEquiv.symm).toModuleIso

def systems : system J i (Q.obj (single 0 M)) ≅
    extSystem J M i ⋙ ModuleCat.uliftFunctor.{1,0} R :=
  NatIso.ofComponents (component J M i) (by
    intro k l f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (ULift.up.{1}) (extTest_natural _ M i (cover J f) x))

def moduleLocal : localH J i (Q.obj (single 0 M)) ≅
    (ModuleCat.uliftFunctor.{1,0} R).obj ((localCohomology J i).obj M) := by
  let := preserves_lift (R := R)
  exact HasColimit.isoOfNatIso (systems J M i) ≪≫
    (preservesColimitIso (ModuleCat.uliftFunctor.{1,0} R) (extSystem J M i)).symm ≪≫
    (ModuleCat.uliftFunctor.{1,0} R).mapIso
      (colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram J) i) M).symm

def toMathlib : localH J i (Q.obj (single 0 M)) ≃ₗ[R] (localCohomology J i).obj M :=
  (moduleLocal J M i).toLinearEquiv.trans ULift.moduleEquiv

theorem vanish_iff :
    IsZero (localH J i (Q.obj (single 0 M))) ↔ IsZero ((localCohomology J i).obj M) := by
  rw [ModuleCat.isZero_iff_subsingleton,ModuleCat.isZero_iff_subsingleton]
  exact (toMathlib J M i).toEquiv.subsingleton_congr

end IsoComm.V23.Support
