import Proof.V24UpperInverse
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits

/-!
# Pullback of sheaves and the map on stalks

We use the unit of the topological inverse image adjunction. Its map
on germs identifies the stalk after pullback with the original stalk
at the image point, for sheaves of rings and of abelian groups alike.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {C : Type 1} [Category.{0} C] {FC : C → C → Type} {CC : C → Type}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{0} C FC]
  [HasColimits C] [HasLimits C] [PreservesLimits (forget C)]
  [PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]

variable (F : Y.Sheaf C) (x : X)

abbrev pulled := (TopCat.Sheaf.pullback C f).obj F

abbrev unit := (TopCat.Sheaf.pullbackPushforwardAdjunction C f).unit.app F

abbrev takeSection (U : Opens Y) :
    F.obj.obj (op U) ⟶ (pulled f F).obj.obj (op ((Opens.map f).obj U)) :=
  (unit f F).hom.app (op U)

private lemma unit_factor :
    (unit f F).hom ≫ (Presheaf.pushforward C f).map
      ((TopCat.Sheaf.pullbackIso C f).hom.app F).hom =
      (Presheaf.pullbackPushforwardAdjunction C f).unit.app F.obj ≫
        (Presheaf.pushforward C f).map
          (toSheafify (Opens.grothendieckTopology X) ((Presheaf.pullback C f).obj F.obj)) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) C
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have e := Adjunction.unit_leftAdjointUniq_hom_app
    (TopCat.Sheaf.pullbackPushforwardAdjunction C f) adj F
  refine (congrArg (TopCat.Sheaf.forget C Y).map e).trans ?_
  dsimp only [adj, TopCat.Sheaf.forget, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Adjunction.comp_unit_app]
  rfl

/-- Canonical identification with the stalk of the inverse image. -/
def pullStalk : F.presheaf.stalk (f x) ≅ (pulled f F).presheaf.stalk x := by
  let P := (Presheaf.pullback C f).obj F.obj
  have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P
  exact Presheaf.stalkPullbackIso C f F.obj x ≪≫
    asIso ((Presheaf.stalkFunctor C x).map (toSheafify (Opens.grothendieckTopology X) P)) ≪≫
    (TopCat.Sheaf.forget C X ⋙ Presheaf.stalkFunctor C x).mapIso
      ((TopCat.Sheaf.pullbackIso C f).app F).symm

lemma germ_takeSection (U : Opens Y) (h : f x ∈ U) :
    takeSection f F U ≫ (pulled f F).presheaf.germ ((Opens.map f).obj U) x h =
      F.presheaf.germ U (f x) h ≫ (pullStalk f F x).hom := by
  let P := (Presheaf.pullback C f).obj F.obj
  let e := (TopCat.Sheaf.pullbackIso C f).app F
  apply (cancel_mono ((TopCat.Sheaf.forget C X ⋙ Presheaf.stalkFunctor C x).map e.hom)).mp
  have hi := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P
  rw [pullStalk, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  change takeSection f F U ≫ _ ≫ (Presheaf.stalkFunctor C x).map e.hom.hom =
    F.presheaf.germ U (f x) h ≫ Presheaf.stalkPullbackHom C f F.obj x ≫
      (Presheaf.stalkFunctor C x).map (toSheafify (Opens.grothendieckTopology X) P)
  rw [Presheaf.stalkFunctor_map_germ, Presheaf.germ_stalkPullbackHom_assoc,
    Presheaf.stalkFunctor_map_germ, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Presheaf.germ (sheafify (Opens.grothendieckTopology X) P)) ((Opens.map f).obj U) x h) (NatTrans.congr_app (unit_factor f F) (op U))

end IsoComm.V23.Ringed
