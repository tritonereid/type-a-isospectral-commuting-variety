import Proof.V24RingedValue

/-!
# Naturality of stalk evaluation for inverse images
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

variable {F G : Y.Sheaf C} (a : F ⟶ G)

lemma takeSection_natural (U : Opens Y) :
    a.hom.app (op U) ≫ takeSection f G U =
      takeSection f F U ≫
      ((TopCat.Sheaf.pullback C f).map a).hom.app (op ((Opens.map f).obj U)) := by
  exact NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C Y).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).unit.naturality a)) (op U)

lemma pullStalk_natural (x : X) :
    (Presheaf.stalkFunctor C (f x)).map a.hom ≫ (pullStalk f G x).hom =
      (pullStalk f F x).hom ≫
        (Presheaf.stalkFunctor C x).map ((TopCat.Sheaf.pullback C f).map a).hom := by
  apply Presheaf.stalk_hom_ext F.presheaf
  intro U h
  rw [Presheaf.stalkFunctor_map_germ_assoc, ← germ_takeSection,
    ← Category.assoc, takeSection_natural, Category.assoc,
    ← Category.assoc (F.presheaf.germ _ _ _) (pullStalk f F x).hom, ← germ_takeSection,
    Category.assoc, Presheaf.stalkFunctor_map_germ]

lemma map_value (U : Opens X) (x : X) (h : x ∈ U) :
    ((TopCat.Sheaf.pullback C f).map a).hom.app (op U) ≫ value f G U x h =
      value f F U x h ≫ (Presheaf.stalkFunctor C (f x)).map a.hom := by
  apply (cancel_mono (pullStalk f G x).hom).mp
  rw [value, value, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, pullStalk_natural, Category.assoc, Iso.inv_hom_id_assoc,
    Presheaf.stalkFunctor_map_germ]

lemma value_map (U : Opens X) (x : X) (h : x ∈ U)
    (s : ToType ((pulled f F).obj.obj (op U))) :
    value f G U x h (((TopCat.Sheaf.pullback C f).map a).hom.app (op U) s) =
      (Presheaf.stalkFunctor C (f x)).map a.hom (value f F U x h s) := by
  rw [← ConcreteCategory.comp_apply, map_value, ConcreteCategory.comp_apply]
  rfl

end IsoComm.V23.Ringed
