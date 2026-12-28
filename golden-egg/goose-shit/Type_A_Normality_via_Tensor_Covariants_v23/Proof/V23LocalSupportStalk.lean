import Proof.V23LocalSupportFunctor
import Proof.V23Epi
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Exact stalks as modules over the local ring -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000

variable {X : Scheme.{0}} (x : X) {F G : X.Modules}

private abbrev stalkAb : X.Modules ⥤ AddCommGrpCat.{0} :=
  Scheme.Modules.toPresheaf _ ⋙ Presheaf.stalkFunctor _ x

private def stalkObject (F : X.Modules) : ModuleCat.{0} (X.presheaf.stalk x) :=
  letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    inferInstanceAs (Module (X.presheaf.stalk x)
      ↑(Presheaf.stalk (X := X.toTopCat) (C := Ab) F.val.presheaf x))
  ModuleCat.of _ (F.presheaf.stalk x)

private theorem stalk_smul (F : X.Modules) (U : X.Opens) (hx : x ∈ U)
    (a : Γ(X, U)) (m : Γ(F, U)) :
    F.presheaf.germ U x hx (a • m) = X.presheaf.germ U x hx a •
      (show stalkObject x F from F.presheaf.germ U x hx m) :=
  PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hx a m

private def stalkHom (f : F ⟶ G) : stalkObject x F ⟶ stalkObject x G :=
  ModuleCat.ofHom (X := stalkObject x F) (Y := stalkObject x G)
    { toFun := fun m => (stalkAb x).map f m
      map_add' := fun a b => map_add ((stalkAb x).map f).hom a b
      map_smul' := by
        intro r z
        obtain ⟨V,hV,a,rfl⟩ := Presheaf.exists_germ_eq X.presheaf r
        obtain ⟨U,i,hU,m,rfl⟩ := Presheaf.exists_le_germ_eq F.presheaf z hV
        rw [← Presheaf.germ_res_apply X.presheaf (homOfLE i) x hU a]
        erw [← stalk_smul x F U hU,
          Presheaf.stalkFunctor_map_germ_apply U x hU f.mapPresheaf,
          Presheaf.stalkFunctor_map_germ_apply U x hU f.mapPresheaf,
          Scheme.Modules.Hom.app_smul, stalk_smul x G U hU]
        rfl }

/-- Stalk retaining the module structure over the stalk of the structure sheaf. -/
def linearStalk : X.Modules ⥤ ModuleCat.{0} (X.presheaf.stalk x) where
  obj := stalkObject x
  map := stalkHom x
  map_id F := by
    ext z
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a z) ((stalkAb x).map_id F)
  map_comp f g := by
    ext z
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a z) ((stalkAb x).map_comp f g)

instance stalk_add : (linearStalk x).Additive where
  map_add := by
    intro F G f g
    have : (stalkAb x).Additive := by
      let H := SheafOfModules.toSheaf.{0} X.ringCatSheaf
      exact inferInstanceAs ((H ⋙ Sheaf.forget Ab X.toTopCat) ⋙
        Presheaf.stalkFunctor _ x).Additive
    ext z
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a z) ((stalkAb x).map_add (f := f) (g := g))

lemma stalk_germ (f : F ⟶ G) (U : X.Opens) (hx : x ∈ U) (m : Γ(F, U)) :
    (linearStalk x).map f (F.presheaf.germ U x hx m) =
      G.presheaf.germ U x hx (f.app U m) :=
  Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf m

theorem exact_forget_sheaf (X : Scheme.{0}) :
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).PreservesHomology := by
  let H := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  have : H.PreservesEpimorphisms := ⟨fun f _ => V19.Cech.Direct.forget_epi (X := X) f⟩
  apply Functor.preservesHomology_of_preservesEpis_and_kernels H

instance linearStalk_exact : (linearStalk x).PreservesHomology := by
  let H : X.Modules ⥤ Sheaf Ab X.toTopCat := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  have : H.Additive := inferInstanceAs (SheafOfModules.toSheaf.{0} X.ringCatSheaf).Additive
  let Z := Sheaf.forget Ab X.toTopCat ⋙ Presheaf.stalkFunctor _ x
  have : H.PreservesHomology := exact_forget_sheaf X
  have : Z.PreservesHomology := Functor.preservesHomologyOfExact Z
  apply Functor.preservesHomology_of_map_exact
  intro S h
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact (ShortComplex.ab_exact_iff_function_exact _).mp ((h.map H).map Z)

variable {R : CommRingCat.{0}} (p : PrimeSpectrum R)

/-- On an affine scheme transport the scalar structure through the canonical
isomorphism from the localized ring. -/
abbrev point : (Spec R).Modules ⥤ ModuleCat.{0} (Localization.AtPrime p.asIdeal) :=
  linearStalk (X := Spec R) p ⋙ ModuleCat.restrictScalars (StructureSheaf.stalkIso R p).toRingHom

end IsoComm.V23.Support
