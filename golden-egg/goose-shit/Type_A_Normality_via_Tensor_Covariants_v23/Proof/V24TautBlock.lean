import Proof.V24TautRep

/-!
# Extracting the column classes of closed atoms

The only additional condition on the atom is horizontal closedness.
It will be achieved by a multiplier in the free coordinates.
-/

noncomputable section
namespace IsoComm.V23.Taut.Columns
open V19.Cx V19.Cech.Direct IsoComm.V23.Taut.Bicomplex CategoryTheory HomologicalComplex Descent
variable {A : Type} [CommRing A] {m t i j : ℕ}
  {X : Square A m t} {Y : Cube A m} (c : Columns X Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma positive (hf : QuasiIso c.inclusion) (pre : Earlier X.grid i)
    (x : X.grid.obj i (j+1)) (hh : X.grid.h i (j+1) x = 0)
    (hv : X.grid.v i (j+1) x = 0) : ∃ y, X.grid.v i j y = x := by
  obtain ⟨p,z,hz,hb⟩ := c.reduce hf pre (by omega) x hh hv
  have he := congrFun (congrFun hz i) (j+1)
  have h₀ : X.grid.H z.val i (j+1) = 0 := by
    cases i with
    | zero => rfl
    | succ i => rw [X.grid.H_succ,hb i (j+1) (by omega),map_zero]
  rw [X.grid.δ_apply,h₀,zero_add,X.grid.V_succ,Pi.sub_apply,Pi.sub_apply,
    X.grid.atom_self,X.grid.atom_ne _ (Or.inr (by omega)),sub_zero] at he
  exact ⟨_,he⟩

lemma bottom_zero (hf : QuasiIso c.inclusion) (x : X.grid.obj 0 0)
    (hh : X.grid.h 0 0 x = 0) (hv : X.grid.v 0 0 x = 0) :
    ∃ y, c.lift 0 y = x := by
  obtain ⟨p,z,hz⟩ := c.boundary hf x hh hv
  have he := congrFun (congrFun hz 0) 0
  rw [X.grid.δ_apply,X.grid.H_zero,X.grid.V_zero,zero_add,Pi.sub_apply,Pi.sub_apply,
    X.grid.atom_self,X.grid.atom_self] at he
  exact ⟨p,(sub_eq_zero.mp he.symm).symm⟩

lemma bottom (hf : QuasiIso c.inclusion) (pre : Earlier X.grid i)
    (ker : ∀ a, a < i → Function.Exact (c.lift a) (X.grid.v a 0))
    (x : X.grid.obj i 0) (hh : X.grid.h i 0 x = 0) (hv : X.grid.v i 0 x = 0) :
    ∃ y, c.lift i y = x := by
  cases i with
  | zero => exact c.bottom_zero hf x hh hv
  | succ i =>
    obtain ⟨p,z,hz,hb⟩ := c.reduce hf pre (by omega) x hh hv
    have hδ : Edge.Below (T := X.grid) (X.grid.δ z.val) 0 := by
      intro a b h
      rw [hz,Pi.sub_apply,Pi.sub_apply,X.grid.atom_ne _ (Or.inr h.ne'),
        X.grid.atom_ne _ (Or.inr h.ne'),sub_self]
    obtain ⟨y,hy⟩ := (ker i (by omega) _).mp (Edge.top_closed hδ hb i)
    have he := congrFun (congrFun hz (i+1)) 0
    rw [X.grid.δ_apply,X.grid.H_succ,X.grid.V_zero,add_zero,← hy,c.comm,
      Pi.sub_apply,Pi.sub_apply,X.grid.atom_self,X.grid.atom_self] at he
    exact ⟨Y.d i y + p,by rw [map_add,he,sub_add_cancel]⟩

end IsoComm.V23.Taut.Columns
