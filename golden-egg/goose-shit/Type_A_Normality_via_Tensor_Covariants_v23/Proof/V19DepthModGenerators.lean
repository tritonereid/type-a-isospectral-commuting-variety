import Proof.V19DepthModOpen

/-! # Local sheaf generators on affine subcharts -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

namespace Generators
open SheafOfModules
variable {M : X.Modules} {U : X.Opens} (σ : (SheafOfModules.over M U).GeneratingSections)
    {a : Spec R ⟶ X} [IsOpenImmersion a] (h : Set.range a ⊆ U)

def arrow : tilde (ModuleCat.of R (σ.I →₀ R)) ⟶ M.restrict a := by
  let b := IsOpenImmersion.lift U.ι a (by rw [U.range_ι]; exact h)
  let F := (overEquiv U).functor ⋙ restrictFunctor b
  let e : SheafOfModules.overFunctor X.ringCatSheaf U ⋙ F ≅ restrictFunctor a :=
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (overFunctorEquiv _) _ ≪≫
      (restrictFunctorComp _ _).symm ≪≫ restrictFunctorCongr (IsOpenImmersion.lift_fac ..)
  have : PreservesColimitsOfSize.{0,0} (restrictFunctor b) := inferInstance
  have : PreservesColimitsOfSize.{0,0} F := inferInstance
  exact (tildeFinsupp _).hom ≫ (σ.map F (restrictUnitIso _).symm).π ≫ (e.app M).hom

instance epi : Epi (arrow σ h) := by
  dsimp only [arrow]
  erw [epi_comp_iff_of_epi,epi_comp_iff_of_isIso]
  exact GeneratingSections.epi _

instance iso [IsIso σ.π] : IsIso (arrow σ h) := by
  dsimp only [arrow]
  erw [isIso_comp_left_iff,isIso_comp_right_iff,
    GeneratingSections.map_π_eq]
  infer_instance

include σ h

theorem free [IsIso σ.π] : Module.Free R (Sec a M) := by
  let e : ModuleCat.of R (σ.I →₀ R) ≅ Sec a M :=
    tilde.isoTop _ ≪≫ moduleSpecΓFunctor.mapIso (asIso (arrow σ h))
  exact Module.Free.of_equiv e.toLinearEquiv

theorem finite [σ.IsFiniteType] [M.IsQuasicoherent] :
    Module.Finite R (Sec a M) := by
  let u : ModuleCat.of R (σ.I →₀ R) ⟶ Sec a M :=
    (tilde.functor R).preimage (arrow σ h ≫ inv (M.restrict a).fromTildeΓ)
  have hu : Epi u := by
    apply (tilde.functor R).epi_of_epi_map
    erw [CategoryTheory.Functor.map_preimage]
    infer_instance
  exact Module.Finite.of_surjective u.hom ((ModuleCat.epi_iff_surjective u).mp hu)

end Generators
end IsoComm.V19.Hilb.Affine
