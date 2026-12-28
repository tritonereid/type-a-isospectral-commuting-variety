import Proof.V19CovProcesiOpen

/-!
# Finite free affine sections and local generators on the scheme
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false




open SheafOfModules CategoryTheory.Limits
variable {X Y : Scheme.{0}} {R S : CommRingCat.{0}}

theorem quasi_affine {i : X ⟶ Y} {f : Spec S ⟶ X} {g : Spec R ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] {F : R ⟶ S}
    (H : IsPullback (Spec.map F) f g i) : ((direct i).restrict g).IsQuasicoherent := by
  refine (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (openIso H).symm ?_
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
  exact isIso_fromTildeΓ_pushforward F (unit _)

variable (M : X.Modules) (a : Spec R ⟶ X) [IsOpenImmersion a]

def overFree (I : Type) (e : free I ≅ M.restrict a) :
    free I ≅ SheafOfModules.over M a.opensRange := by
  let U := a.opensRange
  let b := a.isoOpensRange.inv
  have : PreservesColimitsOfSize.{0,0} (restrictFunctor b) := inferInstance
  refine (overEquiv U).functor.preimageIso ?_
  exact (mapFreeIso (overEquiv U).functor I (Iso.refl _)).symm ≪≫
    mapFreeIso (restrictFunctor b) I (restrictUnitIso b).symm ≪≫
    (restrictFunctor b).mapIso e ≪≫ ((restrictFunctorComp b a).app M).symm ≪≫
      (restrictFunctorCongr a.isoOpensRange_inv_comp).app M ≪≫
      ((overFunctorEquiv U).app M).symm

theorem free_sections [hqc : (M.restrict a).IsQuasicoherent] [Module.Finite R (Sec a M)]
    [Module.Free R (Sec a M)] : ∃ σ : (SheafOfModules.over M a.opensRange).GeneratingSections,
      σ.IsFiniteType ∧ IsIso σ.π := by
  have : IsIso (M.restrict a).fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).mp hqc
  let b := Module.Free.chooseBasis R (Sec a M)
  let I := Module.Free.ChooseBasisIndex R (Sec a M)
  let e : free I ≅ M.restrict a :=
    (tildeFinsupp I).symm ≪≫
      (tilde.functor R).mapIso b.repr.symm.toModuleIso ≪≫ asIso (M.restrict a).fromTildeΓ
  let u := overFree M a I e
  refine ⟨(free.generatingSections I).ofEpi u.hom,⟨inferInstanceAs (Finite I)⟩,?_⟩
  rw [GeneratingSections.ofEpi_π]
  infer_instance

end IsoComm.V19.Hilb.Procesi
