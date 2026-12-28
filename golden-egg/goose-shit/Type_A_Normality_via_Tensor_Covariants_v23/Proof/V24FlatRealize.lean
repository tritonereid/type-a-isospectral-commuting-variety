import Proof.V24FlatPoint

/-! # Extension of maps to skyscraper modules -/

noncomputable section
namespace IsoComm.V23.FlatPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Scheme.Modules IsoComm.V23.Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 72000
variable {X Y : Scheme.{0}} {M L : X.Modules} {U V : X.Opens} (x : X)
variable {x} {N : ModuleCat.{0} (X.presheaf.stalk x)} {J : X.Modules}

namespace Model
variable (D : Model x N J)
variable (f : (linearStalk x).obj M ⟶ N)

def onOpen (U : X.Opens) : M.val.obj (op U) ⟶ J.val.obj (op U) :=
  ModuleCat.ofHom (X := M.val.obj (op U)) (Y := J.val.obj (op U))
    { toFun := fun s => (D.read U).symm (fun hx => f (M.presheaf.germ U x hx.down s))
      map_add' := by
        intro s t
        apply (D.read U).injective
        erw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        funext hx
        exact (congrArg (fun z => f z) (map_add (M.presheaf.germ U x hx.down).hom s t)).trans
          (map_add f.hom _ _)
      map_smul' := by
        intro r s
        apply (D.read U).injective
        erw [AddEquiv.apply_symm_apply]
        funext hx
        erw [D.read_smul, AddEquiv.apply_symm_apply, stalk_smul, map_smul f.hom]
        rfl }

lemma onOpen_apply (U : X.Opens) (hx : x ∈ U) (s : Γ(M,U)) :
    D.read U (D.onOpen f U s) ⟨hx⟩ = f (M.presheaf.germ U x hx s) :=
  congrFun ((D.read U).apply_symm_apply _) ⟨hx⟩

def realize : M ⟶ J := ⟨{
  app := fun U => D.onOpen f U.unop
  naturality := by
    intro U V i
    ext s
    apply (D.read V.unop).injective
    funext hx
    change D.read _ (D.onOpen f V.unop (M.presheaf.map i s)) hx =
      D.read _ (J.presheaf.map i (D.onOpen f U.unop s)) hx
    erw [D.read_res i.unop, D.onOpen_apply, D.onOpen_apply,
      Presheaf.germ_res_apply M.presheaf i.unop]
  }⟩

lemma realize_apply (U : X.Opens) (hx : x ∈ U) (s : Γ(M,U)) :
    D.read U ((D.realize f).app U s) ⟨hx⟩ = f (M.presheaf.germ U x hx s) :=
  D.onOpen_apply f U hx s


include D in
theorem injective [Injective N] : Injective J := by
  constructor
  intro M L g a ha
  obtain ⟨b,hb⟩ := Injective.factors ((linearStalk x).map g ≫ D.eval) ((linearStalk x).map a)
  refine ⟨D.realize b, ?_⟩
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply (D.read U).injective
  funext hx
  change D.read U ((D.realize b).app U (a.app U s)) hx = _
  erw [D.realize_apply, ← stalk_germ x a U hx.down]
  have H := congrArg (fun j => ModuleCat.Hom.hom j (M.presheaf.germ U x hx.down s)) hb
  refine H.trans ?_
  change D.value ((linearStalk x).map g (M.presheaf.germ U x hx.down s)) = _
  rw [stalk_germ]
  exact D.value_germ _ _ _

end Model
end IsoComm.V23.FlatPull
