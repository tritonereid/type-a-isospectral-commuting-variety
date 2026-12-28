import Proof.V19CxFrameProjection
import Proof.V19CxFrameInclusion
import Mathlib.RingTheory.RingHom.Flat

/-!
# One-point projections on the marked affine charts

The selected chart has the same determinant conditions and just one
plane variable. The ring map is a polynomial extension after an explicit
identification of its source with the polynomial plane over the unmarked
chart.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open IsoComm.V19.Hilb.Frame Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def one (S : Finset (Fin (count n m))) : Finset (Fin (count 1 m)) :=
  S.map (matchChart n 1 m).toEmbedding

lemma one_nonempty (hS : S.Nonempty) : (one S).Nonempty := hS.map

lemma one_mono (h : S ⊆ T) : one S ⊆ one T := Finset.map_subset_map.mpr h

lemma one_bare (S : Finset (Fin (count n m))) : bare (one S) = bare S := by
  unfold bare one
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  change matchChart 1 0 m (matchChart n 1 m i) = matchChart n 0 m i
  unfold matchChart
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def transport {L K : Finset (Fin (count 0 m))} (e : L = K) : A L ≃ₐ[ℂ] A K := by
  subst K
  exact AlgEquiv.refl

def toPlane (hS : S.Nonempty) : A (one S) ≃ₐ[ℂ] Unmarked S :=
  let b : ↥(one S) := ⟨_,(one_nonempty hS).choose_spec⟩
  (spectatorEquiv b).trans
    (((renameEquiv (A (bare (one S))) (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)).restrictScalars ℂ).trans
      (mapAlgEquiv (Fin 2) (transport (one_bare S))))

lemma plane_base (hS : S.Nonempty) (u : A (bare (one S))) :
    toPlane hS (insertA (one S) u) = MvPolynomial.C (transport (one_bare S) u) := by
  let b : ↥(one S) := ⟨_,(one_nonempty hS).choose_spec⟩
  change MvPolynomial.map (transport (one_bare S)).toRingEquiv.toRingHom
    (rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (expand b (insertA (one S) u))) = _
  rw [insertA_eq b,expand_base,rename_C,map_C]
  rfl

lemma plane_x (hS : S.Nonempty) : toPlane hS (sx (one S) 0) = X (0 : Fin 2) := by
  let b : ↥(one S) := ⟨_,(one_nonempty hS).choose_spec⟩
  change MvPolynomial.map (transport (one_bare S)).toRingEquiv.toRingHom
    (rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (expand b (sx (one S) 0))) = _
  rw [expand_x,rename_X,map_X]
  rfl

lemma plane_y (hS : S.Nonempty) : toPlane hS (sy (one S) 0) = X (1 : Fin 2) := by
  let b : ↥(one S) := ⟨_,(one_nonempty hS).choose_spec⟩
  change MvPolynomial.map (transport (one_bare S)).toRingEquiv.toRingHom
    (rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (expand b (sy (one S) 0))) = _
  rw [expand_y,rename_X,map_X]
  rfl

def selection (hS : S.Nonempty) (i : Fin n) : A (one S) →ₐ[ℂ] A S :=
  (projectPlane (⟨_,hS.choose_spec⟩ : ↥S) i).comp (toPlane hS).toAlgHom

theorem selection_flat (hS : S.Nonempty) (i : Fin n) :
    (selection hS i).toRingHom.Flat :=
  RingHom.Flat.comp (f:=(toPlane hS).toAlgHom.toRingHom)
    (g:=(projectPlane (⟨_,hS.choose_spec⟩ : ↥S) i).toRingHom)
    (RingHom.Flat.of_bijective (toPlane hS).bijective)
    (projection_flat (⟨_,hS.choose_spec⟩ : ↥S) i)

lemma selection_base (hS : S.Nonempty) (i : Fin n) :
    (selection hS i).comp (insertA (one S)) =
      (insertA S).comp (transport (one_bare S)).toAlgHom := by
  apply AlgHom.ext
  intro u
  rw [selection,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,plane_base,project_C,
    insertA_eq (⟨_,hS.choose_spec⟩ : ↥S)]

lemma selection_x (hS : S.Nonempty) (i : Fin n) :
    selection hS i (sx (one S) 0) = sx S i := by
  rw [selection,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,plane_x,projectPlane,aevalTower_X]
  rfl

lemma selection_y (hS : S.Nonempty) (i : Fin n) :
    selection hS i (sy (one S) 0) = sy S i := by
  rw [selection,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,plane_y,projectPlane,aevalTower_X]
  rfl

end IsoComm.V19.Hilb.Geometric
