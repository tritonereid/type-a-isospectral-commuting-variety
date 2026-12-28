import Proof.V24RingedPush

/-!
# Linearity of the canonical counit

The counit is linear on sections coming from the original space. Local
simultaneous representation of scalars and vectors then proves linearity
on arbitrary opens in the source.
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
variable {R : Y.Sheaf RingCat.{0}}
variable (N : SheafOfModules.{0} (pulled f R))

abbrev ev (U : Opens X) (t : (pulled f (under ((push f R).obj N))).obj.obj (op U)) :
    N.val.obj (op U) := (forgetCounit f N).hom.app (op U) t

lemma ev_res {U V : Opens X} (i : U ⟶ V)
    (t : (pulled f (under ((push f R).obj N))).obj.obj (op V)) :
    (under N).obj.map i.op (ev f N V t) =
      ev f N U ((pulled f (under ((push f R).obj N))).obj.map i.op t) :=
  (ConcreteCategory.congr_hom ((forgetCounit f N).hom.naturality i.op) t).symm

lemma ev_res_take {U : Opens X} (V : Opens Y) (j : U ⟶ (Opens.map f).obj V)
    (b : ((push f R).obj N).val.obj (op V)) :
    ev f N U ((pulled f (under ((push f R).obj N))).obj.map j.op
      (takeSection f (under ((push f R).obj N)) V b)) = (under N).obj.map j.op b := by
  rw [← ev_res]
  exact congrArg ((under N).obj.map j.op ·) (forgetCounit_take f N V b)

lemma res_smul {U V : Opens X} (i : U ⟶ V)
    (r : (pulled f R).obj.obj (op V)) (s : N.val.obj (op V)) :
    (under N).obj.map i.op (r • s) =
      (pulled f R).obj.map i.op r • (show N.val.obj (op U) from (under N).obj.map i.op s) :=
  N.val.map_smul i.op r s

lemma counit_smul (U : Opens X)
    (r : (pulled f R).obj.obj (op U))
    (s : (obj f ((push f R).obj N)).val.obj (op U)) :
    ev f N U (r • s) = r • ev f N U s := by
  let M := (push f R).obj N
  apply Presheaf.section_ext (under N) U
  intro x h
  obtain ⟨W, hW, i, V, j, a, b, ha, hb⟩ := local_lifts f M ⟨x, h⟩ r s
  have hr : (pulled f R).obj.map i.op r =
      (pulled f R).obj.map j.op (takeSection f R V a) := by
    apply value_ext f R
    intro y hy
    rw [value_res, value_res, value_take, ha y hy]
  have hs : (pulled f (under M)).obj.map i.op s =
      (pulled f (under M)).obj.map j.op (takeSection f (under M) V b) := by
    apply value_ext f (under M)
    intro y hy
    rw [value_res, value_res, value_take, hb y hy]
  have hrs : (pulled f (under M)).obj.map i.op (r • s) =
      (pulled f (under M)).obj.map j.op (takeSection f (under M) V (a • b)) := by
    apply value_ext f (under M)
    intro y hy
    rw [value_res, value_res, value_smul, value_take, germ_smul, ha y hy, hb y hy]
  rw [← (under N).presheaf.germ_res_apply i x hW,
    ← (under N).presheaf.germ_res_apply i x hW (r • ev f N U s)]
  congr 1
  change (under N).obj.map i.op (ev f N U (r • s)) =
    (under N).obj.map i.op (r • ev f N U s)
  rw [ev_res, res_smul, ev_res, hr, hs, hrs, ev_res_take, ev_res_take]
  exact res_smul f N j (takeSection f R V a) b

def counitMap : (inverse f R).obj ((push f R).obj N) ⟶ N := by
  refine ⟨PresheafOfModules.homMk (forgetCounit f N).hom ?_⟩
  intro U r s
  exact counit_smul f N U.unop r s

lemma counitMap_under : underMap (counitMap f N) = forgetCounit f N := rfl

def counitTransformation (R : Y.Sheaf RingCat.{0}) : push f R ⋙ inverse f R ⟶ 𝟭 _ where
  app := counitMap f
  naturality _ _ a := by
    apply (SheafOfModules.toSheaf (pulled f R)).map_injective
    exact (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).counit.naturality (underMap a)

end IsoComm.V23.Ringed
