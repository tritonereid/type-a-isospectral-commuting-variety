import Proof.V24TautErase
import Proof.V24TautCEdge

/-!
# Representatives of cycles in one bidegree

A quasi-isomorphism on the total complex represents each closed atom
by a class in the bottom row. If the preceding columns are acyclic,
the intervening boundary can be chosen below the atom.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx V19.Cech.Direct IsoComm.V23.Taut.Bicomplex CategoryTheory HomologicalComplex
variable {A : Type} [CommRing A] {m t i j : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Descent

lemma represent {K : Cplx A} {T : Table A} (f : K ⟶ T.total) (hf : QuasiIso f)
    (n : ℕ) (x : T.slice n) (hx : T.δ x.val = 0) :
    ∃ (p : K.X n) (z : T.slice (n-1)), T.δ z.val =
      x.val - (show T.slice n from f.f n p).val := by
  have hx' : T.total.d n (n+1) x = 0 := by
    rw [T.total_d]
    exact Subtype.ext hx
  obtain ⟨y,hy⟩ := represented T.total n x hx'
  rw [quasiIso_iff] at hf
  have hi := hf n
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective] at hi
  obtain ⟨p,hp⟩ := hi.2 (T.total.homologyπ n y)
  obtain ⟨u,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance p
  rw [on_class,eq_comm,equal_classes,on_cycle,hy] at hp
  obtain ⟨z,hz⟩ := hp
  refine ⟨K.iCycles n u,?_⟩
  cases n with
  | zero =>
    rw [T.total.shape _ _ (by simp)] at hz
    refine ⟨0,?_⟩
    change T.δ 0 = _
    rw [map_zero]
    exact congrArg (fun w : T.slice 0 => w.val) hz
  | succ n =>
    change T.total.d n (n+1) z = _ at hz
    rw [T.total_d] at hz
    exact ⟨z,congrArg (fun w : T.slice (n+1) => w.val) hz⟩

lemma closed_atom {T : Table A} (x : T.obj i j)
    (hh : T.h i j x = 0) (hv : T.v i j x = 0) :
    T.δ (T.atom i j x) = 0 := by
  funext a b
  have h : T.H (T.atom i j x) a b = 0 := by
    cases a with
    | zero => rfl
    | succ a =>
      rw [T.H_succ]
      by_cases e : a = i ∧ b = j
      · obtain ⟨rfl,rfl⟩ := e
        rw [T.atom_self,hh]
      rw [T.atom_ne _ (by omega),map_zero]
  rw [T.δ_apply,h,zero_add]
  cases b with
  | zero => rfl
  | succ b =>
    rw [T.V_succ]
    by_cases e : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := e
      rw [T.atom_self,hv]
      rfl
    rw [T.atom_ne _ (by omega),map_zero]
    rfl

end Descent

namespace Columns
open Descent
variable {X : Square A m t} {Y : Cube A m} (c : Columns X Y)

lemma boundary (hf : QuasiIso c.inclusion) (x : X.grid.obj i j)
    (hh : X.grid.h i j x = 0) (hv : X.grid.v i j x = 0) :
    ∃ (p : Y.Term (i+j)) (z : X.grid.slice (i+j-1)),
      X.grid.δ z.val = X.grid.atom i j x - X.grid.atom (i+j) 0 (c.lift (i+j) p) :=
  represent c.inclusion hf (i+j) ⟨_,X.grid.atom_mem x⟩ (closed_atom x hh hv)

lemma reduce (hf : QuasiIso c.inclusion) (pre : Earlier X.grid i) (hij : 0 < i+j)
    (x : X.grid.obj i j) (hh : X.grid.h i j x = 0) (hv : X.grid.v i j x = 0) :
    ∃ (p : Y.Term (i+j)) (z : X.grid.slice (i+j-1)),
      X.grid.δ z.val = X.grid.atom i j x - X.grid.atom (i+j) 0 (c.lift (i+j) p) ∧
      Edge.Below (T := X.grid) z.val (j-1) := by
  obtain ⟨p,z,hz⟩ := c.boundary hf x hh hv
  have hδ : Edge.Below (T := X.grid) (X.grid.δ z.val) j := by
    intro a b hb
    rw [hz,Pi.sub_apply,Pi.sub_apply,X.grid.atom_ne _ (Or.inr hb.ne'),
      X.grid.atom_ne _ (Or.inr (by omega)),sub_self]
  obtain ⟨u,hu,hu'⟩ := lower pre (by omega) z hδ
  exact ⟨p,u,hu.trans hz,hu'⟩

end Columns
end IsoComm.V23.Taut
