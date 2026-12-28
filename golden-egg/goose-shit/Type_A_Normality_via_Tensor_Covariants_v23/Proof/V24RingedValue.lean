import Proof.V24RingedStalk

/-!
# Germwise evaluation on inverse image sheaves

A section of an inverse image sheaf is determined by its germs at the
image points. A family of such germs defines a section if locally
it is represented by sections of the inverse image.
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

variable (F : Y.Sheaf C)

/-- Evaluation in the stalk on the original space. -/
def value (U : Opens X) (x : X) (h : x ∈ U) :
    (pulled f F).obj.obj (op U) ⟶ F.presheaf.stalk (f x) :=
  (pulled f F).presheaf.germ U x h ≫ (pullStalk f F x).inv

lemma takeSection_value (U : Opens Y) (x : X) (h : f x ∈ U) :
    takeSection f F U ≫ value f F ((Opens.map f).obj U) x h =
      F.presheaf.germ U (f x) h := by
  rw [value, ← Category.assoc, germ_takeSection, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma value_take (U : Opens Y) (x : X) (h : f x ∈ U)
    (s : ToType (F.obj.obj (op U))) :
    value f F ((Opens.map f).obj U) x h (takeSection f F U s) =
      F.presheaf.germ U (f x) h s := by
  rw [← ConcreteCategory.comp_apply, takeSection_value]

lemma value_res {U V : Opens X} (i : U ⟶ V) (x : X) (h : x ∈ U)
    (s : ToType ((pulled f F).obj.obj (op V))) :
    value f F U x h ((pulled f F).obj.map i.op s) =
      value f F V x (i.le h) s := by
  unfold value
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg ((pullStalk f F x).inv ·)
    ((pulled f F).presheaf.germ_res_apply i x h s)

lemma value_ext (U : Opens X) (s t : ToType ((pulled f F).obj.obj (op U)))
    (e : ∀ x (h : x ∈ U), value f F U x h s = value f F U x h t) : s = t := by
  apply Presheaf.section_ext (pulled f F) U
  intro x h
  apply (ConcreteCategory.bijective_of_isIso (pullStalk f F x).inv).1
  simpa only [value, ConcreteCategory.comp_apply] using e x h

lemma agree_local {U V : Opens X} {x : X} (h : x ∈ U) (k : x ∈ V)
    (s : ToType ((pulled f F).obj.obj (op U)))
    (t : ToType ((pulled f F).obj.obj (op V)))
    (e : value f F U x h s = value f F V x k t) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V),
      (pulled f F).obj.map i.op s = (pulled f F).obj.map j.op t := by
  apply (pulled f F).presheaf.germ_eq x h k s t
  apply (ConcreteCategory.bijective_of_isIso (pullStalk f F x).inv).1
  simpa only [value, ConcreteCategory.comp_apply] using e

lemma realize (U : Opens X) (g : ∀ x : X, x ∈ U → ToType (F.presheaf.stalk (f x)))
    (hg : ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ⟶ U)
      (s : ToType ((pulled f F).obj.obj (op V))),
       ∀ y (h : y ∈ V), value f F V y h s = g y (i.le h)) :
    ∃ s : ToType ((pulled f F).obj.obj (op U)),
       ∀ x (h : x ∈ U), value f F U x h s = g x h := by
  choose V hx i s hs using hg
  have cover : U ≤ iSup V := by
    intro x h
    simp only [Opens.mem_iSup]
    exact ⟨⟨x, h⟩, hx ⟨x, h⟩⟩
  have compat : Presheaf.IsCompatible (pulled f F).obj V s := by
    intro x y
    apply value_ext f F
    intro z h
    rw [value_res, value_res, hs, hs]
  obtain ⟨t, ht, -⟩ := (pulled f F).existsUnique_gluing' V U i cover s compat
  refine ⟨t, fun x h => ?_⟩
  have ht' : (pulled f F).obj.map (i ⟨x,h⟩).op t = s ⟨x,h⟩ := ht _
  rw [← value_res f F (i ⟨x, h⟩) x (hx ⟨x, h⟩) t, ht', hs]

end IsoComm.V23.Ringed
