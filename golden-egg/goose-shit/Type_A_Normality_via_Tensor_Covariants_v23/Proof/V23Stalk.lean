import Proof.V23SheafRead
import Proof.V19CxTensorUpper

/-! # The actual sheaf stalk of a module on an affine scheme -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}}

open StructureSheaf

def atPrime (p : PrimeSpectrum R) : (Spec R).Modules ⥤ AddCommGrpCat.{0} :=
  Scheme.Modules.toPresheaf _ ⋙ Presheaf.stalkFunctor _ p

variable {M N : ModuleCat.{0} R} (p : PrimeSpectrum R)

abbrev fiber (M : ModuleCat.{0} R) := (tilde M).presheaf.stalk p

def toGerms (M : ModuleCat.{0} R) : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[R] fiber p M :=
  IsLocalizedModule.iso _ (tilde.toStalk M p).hom

theorem germ_scalar (U : (Spec R).Opens) (hp : p ∈ U)
    (r : R) (x : (tilde M).val.obj (.op U)) :
    (tilde M).presheaf.germ U p hp
      ((show (Spec R).presheaf.obj (.op U) from
        algebraMap R ((structureSheafInType R R).obj.obj (.op U)) r) • x) =
      r • (show fiber p M from (tilde M).presheaf.germ U p hp x) := by
  change _ = toStalk R p r • (show ↑(TopCat.Presheaf.stalk (X := PrimeSpectrum.Top R) (C := Ab) (moduleStructurePresheaf R M).presheaf p) from _)
  erw [← algebraMap_germ_apply U p hp]
  exact PresheafOfModules.germ_smul (moduleStructurePresheaf R M) p U hp _ _

theorem natural_germ (f : M ⟶ N) (U : (Spec R).Opens) (hp : p ∈ U)
    (x : (tilde M).val.obj (.op U)) :
    (atPrime p).map (tilde.map f) ((tilde M).presheaf.germ U p hp x) =
      (tilde N).presheaf.germ U p hp ((tilde.map f).val.app (.op U) x) :=
  Presheaf.stalkFunctor_map_germ_apply U p hp
    ((Scheme.Modules.toPresheaf _).map (tilde.map f)) x

def germMap (f : M ⟶ N) : fiber p M →ₗ[R] fiber p N where
  toFun x := (atPrime p).map (tilde.map f) x
  map_add' x y := map_add ((atPrime p).map (tilde.map f)).hom x y
  map_smul' r x := by
    obtain ⟨U,hp,z,rfl⟩ := Presheaf.exists_germ_eq (tilde M).presheaf x
    erw [← germ_scalar p U hp r z,natural_germ,natural_germ]
    erw [map_smul]
    exact germ_scalar _ _ _ _ _

theorem germMap_global (f : M ⟶ N) (x : M) :
    germMap p f (tilde.toStalk M p x) = tilde.toStalk N p (f x) := by
  have hw := congrArg (fun w => ModuleCat.Hom.hom w x) (tilde.toOpen_map_app f ⊤)
  exact (natural_germ p f ⊤ (by simp) (tilde.toOpen M ⊤ x)).trans
    (congrArg (fun w => (tilde N).presheaf.germ ⊤ p (by simp) w) hw)


theorem toGerms_map (f : M ⟶ N) (x : LocalizedModule p.asIdeal.primeCompl M) :
    (atPrime p).map (tilde.map f) (toGerms p M x) =
      toGerms p N (LocalizedModule.map p.asIdeal.primeCompl f.hom x) := by
  let S := p.asIdeal.primeCompl
  have h : (germMap p f).comp (toGerms p M).toLinearMap =
      (toGerms p N).toLinearMap.comp ((LocalizedModule.map S f.hom).restrictScalars R) := by
    apply IsLocalizedModule.ext S (LocalizedModule.mkLinearMap S M)
      (IsLocalizedModule.map_units (tilde.toStalk N p).hom)
    apply LinearMap.ext
    intro y
    change germMap p f (toGerms p M (LocalizedModule.mk y (1:S))) =
      toGerms p N (LocalizedModule.map S f.hom (LocalizedModule.mk y 1))
    rw [LocalizedModule.map_mk,toGerms,toGerms,IsLocalizedModule.iso_mk_one,
      IsLocalizedModule.iso_mk_one]
    exact germMap_global p f y
  exact DFunLike.congr_fun h x

end IsoComm.V23.Affine
