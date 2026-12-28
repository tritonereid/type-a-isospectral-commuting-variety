import Proof.V24RingedValue

/-!
# Simultaneous local representatives for scalars and vectors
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

/-- The underlying sheaf of abelian groups. -/
abbrev under : Y.Sheaf AddCommGrpCat.{0} := (SheafOfModules.toSheaf R).obj M

lemma representatives (x : Y) (r : R.presheaf.stalk x) (s : (under M).presheaf.stalk x) :
    ∃ (U : Opens Y) (h : x ∈ U) (a : R.obj.obj (op U)) (b : M.val.obj (op U)),
      R.presheaf.germ U x h a = r ∧ (under M).presheaf.germ U x h b = s := by
  obtain ⟨V, hV, a, ha⟩ := R.presheaf.exists_germ_eq r
  obtain ⟨U, i, h, b, hb⟩ := (under M).presheaf.exists_le_germ_eq s hV
  exact ⟨U, h, R.obj.map (homOfLE i).op a, b,
    (R.presheaf.germ_res_apply (homOfLE i) x h a).trans ha, hb⟩

lemma local_lifts {U : Opens X} (x : U)
    (r : (pulled f R).obj.obj (op U)) (s : (pulled f (under M)).obj.obj (op U)) :
    ∃ (W : Opens X) (_ : x.val ∈ W) (i : W ⟶ U)
      (V : Opens Y) (j : W ⟶ (Opens.map f).obj V)
      (a : R.obj.obj (op V)) (b : M.val.obj (op V)),
      (∀ y (h : y ∈ W), value f R U y (i.le h) r =
        R.presheaf.germ V (f y) (j.le h) a) ∧
      (∀ y (h : y ∈ W), value f (under M) U y (i.le h) s =
        (under M).presheaf.germ V (f y) (j.le h) b) := by
  obtain ⟨V, hV, a, b, ha, hb⟩ := representatives M (f x)
    (value f R U x x.property r) (value f (under M) U x x.property s)
  obtain ⟨A, hA, i, j, e⟩ := agree_local f R x.property
    (show x.val ∈ (Opens.map f).obj V from hV) r (takeSection f R V a)
    (ha.symm.trans (value_take f R V x hV a).symm)
  obtain ⟨B, hB, p, q, d⟩ := agree_local f (under M) x.property
    (show x.val ∈ (Opens.map f).obj V from hV) s (takeSection f (under M) V b)
    (hb.symm.trans (value_take f (under M) V x hV b).symm)
  refine ⟨A ⊓ B, ⟨hA, hB⟩, homOfLE inf_le_left ≫ i, V,
    homOfLE inf_le_left ≫ j, a, b, ?_, ?_⟩
  · intro y h
    rw [← value_res f R i y h.1, e, value_res, value_take]
  · intro y h
    rw [← value_res f (under M) p y h.2, d, value_res, value_take]

end IsoComm.V23.Ringed
