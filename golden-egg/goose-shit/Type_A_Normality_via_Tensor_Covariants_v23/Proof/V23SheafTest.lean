import Proof.V23DetectBasic

/-! # Quasi-isomorphisms detected on a basis after taking sections -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}


abbrev view (R : CommRingCat.{0}) :=
  forgetM R ⋙ PresheafOfModules.restrictScalars (𝟙 (Spec R).ringCatSheaf.obj)

lemma sheaf_test {K L : FComplex R}
    (f : K ⟶ L) (h : ∀ r : R, QuasiIso (((sec (R := R) (basicOpen r)).mapHomologicalComplex _).map f)) :
    QuasiIso f := by
  let g := ((view R).mapHomologicalComplex _).map f
  let e := NatIso.mapHomologicalComplex
    (asIso (PresheafOfModules.sheafificationAdjunction.{0}
      (𝟙 (Spec R).ringCatSheaf.obj)).counit) (ComplexShape.up ℕ)
  have h' : QuasiIso (((backM R).mapHomologicalComplex _).map g) :=
    presheaf_test g (fun r => by
      let H := (sec (R := R) (basicOpen r)).mapHomologicalComplex (ComplexShape.up ℕ)
      have : QuasiIso (H.map f) := h r
      exact HomologicalComplex.quasiIso_map_of_preservesHomology (H.map f)
        (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))
  exact quasiIso_of_arrow_mk_iso (((backM R).mapHomologicalComplex _).map g) f
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm)

end IsoComm.V23.Affine
