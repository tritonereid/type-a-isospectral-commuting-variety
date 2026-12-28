import Proof.V24RingedObject
import Proof.V24RingedNatural

/-!
# Functorial module inverse image and compatibility with forgetting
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
variable {R : Y.Sheaf RingCat.{0}} {M N : SheafOfModules.{0} R}

abbrev underMap (a : M ⟶ N) : under M ⟶ under N :=
  (SheafOfModules.toSheaf R).map a

lemma germ_smul (M : SheafOfModules.{0} R) (U : Opens Y) (y : Y) (h : y ∈ U)
    (r : R.obj.obj (op U)) (s : M.val.obj (op U)) :
    (under M).presheaf.germ U y h (r • s) =
      R.presheaf.germ U y h r • (under M).presheaf.germ U y h s :=
  M.val.germ_ringCat_smul y U h r s

lemma stalk_smul (a : M ⟶ N) (y : Y)
    (r : R.presheaf.stalk y) (s : (under M).presheaf.stalk y) :
    (Presheaf.stalkFunctor AddCommGrpCat y).map (underMap a).hom (r • s) =
      r • (show (under N).presheaf.stalk y from
        (Presheaf.stalkFunctor AddCommGrpCat y).map (underMap a).hom s) := by
  obtain ⟨U, h, r, s, rfl, rfl⟩ := representatives M y r s
  rw [← germ_smul, Presheaf.stalkFunctor_map_germ_apply,
    Presheaf.stalkFunctor_map_germ_apply]
  change (under N).presheaf.germ U y h ((a.val.app _).hom (r • s)) =
    R.presheaf.germ U y h r • (under N).presheaf.germ U y h ((a.val.app _).hom s)
  rw [map_smul, germ_smul]

def map (a : M ⟶ N) : obj f M ⟶ obj f N := by
  let b := (TopCat.Sheaf.pullback AddCommGrpCat f).map (underMap a)
  refine ⟨PresheafOfModules.homMk b.hom ?_⟩
  intro U r s
  apply value_ext f (under N) U.unop
  intro x h
  change value f (under N) U.unop x h (b.hom.app (op U.unop) (r • s)) =
    value f (under N) U.unop x h
      (r • (show (obj f N).val.obj (op U.unop) from b.hom.app (op U.unop) s))
  dsimp only [b]
  rw [value_map, value_smul, value_smul, value_map, stalk_smul]

lemma under_map (a : M ⟶ N) :
    underMap (map f a) = (TopCat.Sheaf.pullback AddCommGrpCat f).map (underMap a) :=
  rfl

/-- The inverse image over the pulled-back ring, before any extension of scalars. -/
def inverse (R : Y.Sheaf RingCat.{0}) :
    SheafOfModules.{0} R ⥤ SheafOfModules.{0} (pulled f R) where
  obj := obj f
  map := map f
  map_id M := by
    apply (SheafOfModules.toSheaf (pulled f R)).map_injective
    change underMap (map f (𝟙 M)) = _
    rw [under_map]
    simp only [underMap, CategoryTheory.Functor.map_id]
    rfl
  map_comp a b := by
    apply (SheafOfModules.toSheaf (pulled f R)).map_injective
    change underMap (map f (a ≫ b)) = underMap (map f a ≫ map f b)
    rw [under_map, show underMap (map f a ≫ map f b) =
      underMap (map f a) ≫ underMap (map f b) from rfl, under_map, under_map]
    simp only [underMap, CategoryTheory.Functor.map_comp]

/-- The comparison is the identity on the underlying additive inverse image. -/
def forgetIso (R : Y.Sheaf RingCat.{0}) :
    inverse f R ⋙ SheafOfModules.toSheaf (pulled f R) ≅
      SheafOfModules.toSheaf R ⋙ TopCat.Sheaf.pullback AddCommGrpCat f :=
  Iso.refl _

end IsoComm.V23.Ringed
