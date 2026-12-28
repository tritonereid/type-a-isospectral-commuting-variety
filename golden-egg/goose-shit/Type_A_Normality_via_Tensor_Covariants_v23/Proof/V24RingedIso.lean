import Proof.V24RingedFunctor

/-!
# The stalk formula over the canonical ring isomorphism

The isomorphism of underlying additive stalks is semilinear over the
corresponding isomorphism of ring stalks. It is natural in the module.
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
variable {R : Y.Sheaf RingCat.{0}} (M : SheafOfModules.{0} R)
variable (x : X)

/-- The inverse image ring stalk with its canonical ring equivalence. -/
def ringStalk (R : Y.Sheaf RingCat.{0}) :
    (pulled f R).presheaf.stalk x ≃+* R.presheaf.stalk (f x) :=
  RingEquiv.ofBijective (pullStalk f R x).inv.hom
    (ConcreteCategory.bijective_of_isIso (pullStalk f R x).inv)

/-- The additive isomorphism of the module stalks commutes with scalar multiplication. -/
lemma inverseStalk_smul (r : (pulled f R).presheaf.stalk x)
    (s : (under (obj f M)).presheaf.stalk x) :
    (pullStalk f (under M) x).inv (r • s) =
      ringStalk f x R r • (pullStalk f (under M) x).inv s := by
  obtain ⟨U, h, r, s, rfl, rfl⟩ := representatives (obj f M) x r s
  rw [← germ_smul]
  exact value_smul f M U x h r s

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The canonical semilinear stalk identification over the ring stalk equivalence. -/
def moduleStalk :
    (under ((inverse f R).obj M)).presheaf.stalk x ≃ₛₗ[(ringStalk f x R :
      (pulled f R).presheaf.stalk x →+* R.presheaf.stalk (f x))]
      (under M).presheaf.stalk (f x) where
  toFun := (pullStalk f (under M) x).inv
  invFun := (pullStalk f (under M) x).hom
  left_inv t := ConcreteCategory.congr_hom (pullStalk f (under M) x).inv_hom_id t
  right_inv t := ConcreteCategory.congr_hom (pullStalk f (under M) x).hom_inv_id t
  map_add' u v := (pullStalk f (under M) x).inv.hom.map_add u v
  map_smul' r s := inverseStalk_smul f M x r s

lemma moduleStalk_germ (U : Opens X) (h : x ∈ U)
    (s : ((inverse f R).obj M).val.obj (op U)) :
    moduleStalk f M x ((under ((inverse f R).obj M)).presheaf.germ U x h s) =
      value f (under M) U x h s := rfl

lemma moduleStalk_natural {N : SheafOfModules.{0} R} (a : M ⟶ N)
    (s : (under ((inverse f R).obj M)).presheaf.stalk x) :
    moduleStalk f N x
      ((Presheaf.stalkFunctor AddCommGrpCat x).map (underMap ((inverse f R).map a)).hom s) =
      (Presheaf.stalkFunctor AddCommGrpCat (f x)).map (underMap a).hom
        (moduleStalk f M x s) := by
  obtain ⟨U, h, t, rfl⟩ := (under ((inverse f R).obj M)).presheaf.exists_germ_eq s
  rw [Presheaf.stalkFunctor_map_germ_apply, moduleStalk_germ, moduleStalk_germ]
  exact value_map f (underMap a) U x h t

end IsoComm.V23.Ringed
