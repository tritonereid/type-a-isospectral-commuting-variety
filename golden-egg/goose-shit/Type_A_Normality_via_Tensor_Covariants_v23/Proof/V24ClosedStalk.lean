import Proof.V24RingedAdjunction

/-! # Direct image along a closed embedding

On the closed subspace, the unit of inverse image followed by direct
image induces an isomorphism of stalks. Outside it the direct image
has zero stalks. The scalar ring on the subspace is the actual inverse
image of the ambient ring.
-/

noncomputable section
namespace IsoComm.V23.Closed
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Ringed
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {R : Y.Sheaf RingCat.{0}}

abbrev Ab := AddCommGrpCat.{0}

abbrev atPoint (R : Y.Sheaf RingCat.{0}) (y : Y) : SheafOfModules.{0} R ⥤ Ab :=
  SheafOfModules.toSheaf R ⋙ Upper.stalk y

lemma unit_composite (M : SheafOfModules.{0} R) (x : X) :
    (atPoint R (f x)).map (unitMap f M) ≫
      (pulled f (under M)).presheaf.stalkPushforward Ab f x =
        (pullStalk f (under M) x).hom := by
  change (Presheaf.stalkFunctor Ab (f x)).map (unit f (under M)).hom ≫ _ = _
  apply Presheaf.stalk_hom_ext
  intro U h
  rw [Presheaf.stalkFunctor_map_germ_assoc]
  exact (congrArg (takeSection f (under M) U ≫ ·)
    (Presheaf.stalkPushforward_germ Ab f (pulled f (under M)).presheaf U x h)).trans
      (germ_takeSection f (under M) x U h)

lemma unit_on_image (hf : Topology.IsInducing f) (M : SheafOfModules.{0} R) (x : X) :
    IsIso ((atPoint R (f x)).map (unitMap f M)) := by
  have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab (f:=f) hf
    (pulled f (under M)).presheaf x
  exact IsIso.of_isIso_fac_right (unit_composite f M x)

lemma push_outside (hf : Topology.IsClosedEmbedding f)
    (N : SheafOfModules.{0} (pulled f R)) (y : Y) (hy : y ∉ Set.range f) :
    IsZero ((atPoint R y).obj ((push f R).obj N)) := by
  let A := (TopCat.Sheaf.pushforward Ab f).obj (under N)
  change IsZero (A.presheaf.stalk y)
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro t
  obtain ⟨U,h,s,rfl⟩ := A.presheaf.exists_germ_eq t
  let W : Opens Y := ⟨(Set.range f)ᶜ,hf.isClosed_range.isOpen_compl⟩
  let i : U ⊓ W ⟶ U := homOfLE inf_le_left
  have e : A.presheaf.map i.op s = 0 := by
    apply Presheaf.section_ext (under N) ((Opens.map f).obj (U ⊓ W))
    intro x hx
    exact (hx.2 ⟨x,rfl⟩).elim
  rw [← A.presheaf.germ_res_apply i y ⟨h,hy⟩,e,map_zero]

def Supported (M : SheafOfModules.{0} R) : Prop :=
  ∀ y : Y, y ∉ Set.range f → IsZero ((atPoint R y).obj M)

theorem unit_iso (hf : Topology.IsClosedEmbedding f)
    (M : SheafOfModules.{0} R) (h : Supported f M) :
    IsIso (unitMap f M) := by
  suffices IsIso ((SheafOfModules.toSheaf R).map (unitMap f M)) from
    isIso_of_reflects_iso _ (SheafOfModules.toSheaf R)
  apply (Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hy
    exact unit_on_image f hf.isInducing M x
  · exact (h y hy).isIso (push_outside f hf _ y hy) _

end IsoComm.V23.Closed
