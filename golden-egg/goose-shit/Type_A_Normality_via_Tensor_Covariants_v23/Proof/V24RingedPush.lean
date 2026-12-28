import Proof.V24RingedFunctor

/-!
# Pushforward along the canonical morphism of ringed spaces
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

/-- The ring map on sections is the unit of the adjunction for the original ring. -/
abbrev ringMap (R : Y.Sheaf RingCat.{0}) :
    R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj (pulled f R) :=
  unit f R

/-- Direct image of modules with scalars restricted along the canonical ring map. -/
abbrev push (R : Y.Sheaf RingCat.{0}) :
    SheafOfModules.{0} (pulled f R) ⥤ SheafOfModules.{0} R :=
  SheafOfModules.pushforward (ringMap f R)

variable {R : Y.Sheaf RingCat.{0}}
variable (N : SheafOfModules.{0} (pulled f R))

lemma under_push : under ((push f R).obj N) =
    (TopCat.Sheaf.pushforward AddCommGrpCat f).obj (under N) := rfl

lemma push_smul (V : Opens Y) (r : R.obj.obj (op V))
    (s : ((push f R).obj N).val.obj (op V)) :
    (r • s : ((push f R).obj N).val.obj (op V)) =
      (takeSection f R V r • (show N.val.obj (op ((Opens.map f).obj V)) from s)) := rfl

def unitMap (M : SheafOfModules.{0} R) : M ⟶ (push f R).obj ((inverse f R).obj M) := by
  refine ⟨PresheafOfModules.homMk (unit f (under M)).hom ?_⟩
  intro U r s
  exact take_smul f M U.unop r s

lemma unitMap_under (M : SheafOfModules.{0} R) : underMap (unitMap f M) = unit f (under M) :=
  rfl

def unitTransformation (R : Y.Sheaf RingCat.{0}) : 𝟭 _ ⟶ inverse f R ⋙ push f R where
  app := unitMap f
  naturality _ _ a := by
    apply (SheafOfModules.toSheaf R).map_injective
    exact (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).unit.naturality (underMap a)

abbrev forgetCounit :
    pulled f (under ((push f R).obj N)) ⟶ under N :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).counit.app (under N)

lemma forgetCounit_take (V : Opens Y)
    (s : ((push f R).obj N).val.obj (op V)) :
    (forgetCounit f N).hom.app (op ((Opens.map f).obj V))
      (takeSection f (under ((push f R).obj N)) V s) = s := by
  have h := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).right_triangle_components
    (under N)
  have e := NatTrans.congr_app (congrArg (TopCat.Sheaf.forget AddCommGrpCat Y).map h) (op V)
  exact ConcreteCategory.congr_hom e s

end IsoComm.V23.Ringed
