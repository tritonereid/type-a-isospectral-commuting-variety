import Proof.V24RingedScalar

/-!
# The inverse image sheaf over the inverse image ring

The restriction maps are semilinear because they preserve every germ
over the smaller open. The underlying additive sheaf is unchanged.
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


def obj : SheafOfModules.{0} (pulled f R) := by
  letI (U : (Opens X)ᵒᵖ) :
      Module ((pulled f R).obj.obj U) ((pulled f (under M)).obj.obj U) :=
    localModule f M U.unop
  refine ⟨PresheafOfModules.ofPresheaf (R := (pulled f R).obj)
    (pulled f (under M)).obj ?_, (pulled f (under M)).property⟩
  intro U V i r s
  apply value_ext f (under M) V.unop
  intro x h
  change value f (under M) V.unop x h
      ((pulled f (under M)).obj.map i.unop.op (scalar f M U.unop r s)) =
    value f (under M) V.unop x h
      (scalar f M V.unop ((pulled f R).obj.map i.unop.op r)
        ((pulled f (under M)).obj.map i.unop.op s))
  rw [value_res, value_scalar, value_scalar, value_res, value_res]

lemma under_obj : under (obj f M) = pulled f (under M) := rfl

lemma value_smul (U : Opens X) (x : X) (h : x ∈ U)
    (r : (pulled f R).obj.obj (op U))
    (s : (obj f M).val.obj (op U)) :
    value f (under M) U x h (r • s) =
      value f R U x h r • value f (under M) U x h s :=
  value_scalar f M U x h r s

lemma take_smul (V : Opens Y) (r : R.obj.obj (op V)) (s : M.val.obj (op V)) :
    takeSection f (under M) V (r • s) =
      takeSection f R V r • (show (obj f M).val.obj (op ((Opens.map f).obj V))
        from takeSection f (under M) V s) := by
  apply value_ext f (under M)
  intro x h
  rw [value_smul, value_take, value_take, value_take]
  exact M.val.germ_ringCat_smul (f x) V h r s

end IsoComm.V23.Ringed
