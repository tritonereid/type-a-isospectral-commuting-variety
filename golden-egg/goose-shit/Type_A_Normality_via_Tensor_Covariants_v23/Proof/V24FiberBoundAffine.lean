import Proof.V24FiberBoundNormalize
import Proof.V23PushforwardCech

/-!
# Affineness of finite intersections of linear charts

The normalized coordinates span the unit ideal. Restricted to any
subopen, their basic opens recover its intersections with the original
charts. On a finite intersection of linear charts each such intersection
is affine by successive principal restriction.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open V19 V19.Cech V19.Cech.Direct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 95000
variable {X : Scheme.{0}} {t : ℕ}

namespace Frame
variable (F : Frame X t) (c : Fin t → Γ(X,⊤))

theorem affine_sub {W : X.Opens} (hw : W ≤ F.locus c)
    (ha : ∀ i, IsAffineOpen (W ⊓ F.U i)) : IsAffineOpen W := by
  let v := fun i => ringRes hw (F.normalized c i)
  refine isAffineOpen_of_isAffineOpen_basicOpen W (Set.range v) ?_ ?_
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun i => ringRes (show W ≤ ⊤ from le_top) (c i), ?_⟩
    have h := congrArg (ringRes hw) (F.combination c)
    simp only [map_sum, map_mul, ringRes_ringRes, map_one] at h
    exact h
  · rintro _ ⟨i, rfl⟩
    dsimp only [v]
    rw [basic_res, F.basic_normalized, ← inf_assoc, inf_eq_left.mpr hw]
    exact ha i

theorem affine_locus : IsAffineOpen (F.locus c) := by
  apply F.affine_sub c le_rfl
  intro i
  rw [F.locus_inter]
  exact (F.affine i).basicOpen _

lemma intersect_affine {W : X.Opens} (i : Fin t)
    (h : IsAffineOpen (W ⊓ F.U i)) :
    IsAffineOpen ((F.locus c ⊓ W) ⊓ F.U i) := by
  have hw : W ⊓ F.U i ≤ F.U i := inf_le_right
  have e := h.basicOpen (ringRes hw (F.form c i))
  rw [basic_res, ← show F.locus c ⊓ F.U i = X.basicOpen (F.form c i) from
    F.locus_inter c i] at e
  convert e using 1
  exact (show _ = _ from by simp only [inf_assoc, inf_left_comm, inf_comm, inf_idem])

variable {r : ℕ} (a : Fin r → Fin t → Γ(X,⊤))

theorem affine_faces {W : X.Opens} (hw : ∀ i, IsAffineOpen (W ⊓ F.U i)) :
    affineFaces W (fun k => F.locus (a k)) := by
  intro D hD
  have aux (S : Finset (Fin r)) (i : Fin t) :
      IsAffineOpen (face W (fun k => F.locus (a k)) S ⊓ F.U i) := by
    induction S using Finset.induction_on with
    | empty => rw [face_empty]; exact hw i
    | insert k S _ ih =>
      rw [face_insert]
      exact F.intersect_affine (a k) i ih
  obtain ⟨k,hk⟩ := hD
  exact F.affine_sub (a k) (inf_le_right.trans (Finset.inf_le hk)) (aux D)

theorem affine_principal (s : Γ(X,⊤)) :
    affineFaces (X.basicOpen s) (fun k => F.locus (a k)) := by
  apply F.affine_faces
  intro i
  have h := (F.affine i).basicOpen (ringRes (show F.U i ≤ ⊤ from le_top) s)
  rw [basic_res, inf_comm] at h
  exact h

end Frame
end IsoComm.V23.FiberBound
