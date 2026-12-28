import Proof.V24RingedLocal

/-!
# Module structure on the inverse image

Scalar multiplication is characterized germwise. Its existence follows by
lifting the two arguments together to a neighborhood in the original space,
multiplying there, and gluing the resulting local sections.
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

scoped instance stalkModule (x : Y) :
    Module (R.presheaf.stalk x) ((under M).presheaf.stalk x) :=
  inferInstanceAs (Module (R.presheaf.stalk x) ↑(Presheaf.stalk M.val.presheaf x))

lemma exists_smul (U : Opens X) (r : (pulled f R).obj.obj (op U))
    (s : (pulled f (under M)).obj.obj (op U)) :
    ∃ t : (pulled f (under M)).obj.obj (op U),
      ∀ x (h : x ∈ U), value f (under M) U x h t =
        value f R U x h r • value f (under M) U x h s := by
  apply realize
  intro x
  obtain ⟨W, hW, i, V, j, a, b, ha, hb⟩ := local_lifts f M x r s
  refine ⟨W, hW, i, (pulled f (under M)).obj.map j.op
    (takeSection f (under M) V (a • b)), ?_⟩
  intro y h
  rw [value_res, value_take, ha y h, hb y h]
  exact M.val.germ_ringCat_smul (f y) V (j.le h) a b

def scalar (U : Opens X) (r : (pulled f R).obj.obj (op U))
    (s : (pulled f (under M)).obj.obj (op U)) :
    (pulled f (under M)).obj.obj (op U) :=
  (exists_smul f M U r s).choose

lemma value_scalar (U : Opens X) (x : X) (h : x ∈ U)
    (r : (pulled f R).obj.obj (op U))
    (s : (pulled f (under M)).obj.obj (op U)) :
    value f (under M) U x h (scalar f M U r s) =
      value f R U x h r • value f (under M) U x h s :=
  (exists_smul f M U r s).choose_spec x h

@[instance_reducible]
def localModule (U : Opens X) :
    Module ((pulled f R).obj.obj (op U)) ((pulled f (under M)).obj.obj (op U)) where
  smul := scalar f M U
  mul_smul r t s := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) = value f (under M) U x h (scalar f M U _ (scalar f M U _ _))
    rw [value_scalar, value_scalar, value_scalar, map_mul, mul_smul]
  one_smul s := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) = _
    rw [value_scalar, map_one, one_smul]
  zero_smul s := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) = _
    rw [value_scalar, map_zero, zero_smul, map_zero]
  smul_zero r := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) = _
    rw [value_scalar, map_zero, smul_zero]
  add_smul r t s := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) =
      value f (under M) U x h (scalar f M U _ _ + scalar f M U _ _)
    rw [value_scalar, map_add, map_add, value_scalar, value_scalar, add_smul]
  smul_add r s t := by
    apply value_ext f (under M)
    intro x h
    change value f (under M) U x h (scalar f M U _ _) =
      value f (under M) U x h (scalar f M U _ _ + scalar f M U _ _)
    rw [value_scalar, map_add, map_add, value_scalar, value_scalar, smul_add]

end IsoComm.V23.Ringed
