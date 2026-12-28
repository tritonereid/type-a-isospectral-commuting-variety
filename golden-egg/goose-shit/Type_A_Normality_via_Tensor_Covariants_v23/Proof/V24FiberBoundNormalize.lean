import Proof.V24FiberBoundFrame

/-!
# Ratios with a linear form as denominator

On the nonvanishing locus of the linear form, its ratios with individual
coordinates are global functions. They form a unimodular tuple and their
basic opens recover the original charts there.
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

lemma invertible (i : Fin t) :
    IsUnit (ringRes (F.patch_le c i) (F.form c i)) := res_isUnit _ le_rfl

def ratio (i k : Fin t) : Γ(X, F.patch c i) :=
  (isUnit_iff_exists_inv.mp (F.invertible c i)).choose *
    ringRes (F.patch_le c i) (F.coord i k)

lemma denominator (i k : Fin t) :
    ringRes (F.patch_le c i) (F.form c i) * F.ratio c i k =
      ringRes (F.patch_le c i) (F.coord i k) := by
  rw [ratio, ← mul_assoc, (isUnit_iff_exists_inv.mp (F.invertible c i)).choose_spec, one_mul]

lemma res_denominator (i k : Fin t) {W : X.Opens} (h : W ≤ F.patch c i) :
    ringRes (h.trans (F.patch_le c i)) (F.form c i) * ringRes h (F.ratio c i k) =
      ringRes (h.trans (F.patch_le c i)) (F.coord i k) := by
  have e := congrArg (ringRes h) (F.denominator c i k)
  rw [map_mul, ringRes_ringRes, ringRes_ringRes] at e
  exact e

lemma compatible (k i j : Fin t) :
    ringRes (show F.patch c i ⊓ F.patch c j ≤ F.patch c i from inf_le_left) (F.ratio c i k) =
      ringRes inf_le_right (F.ratio c j k) := by
  let W := F.patch c i ⊓ F.patch c j
  have hi : W ≤ F.patch c i := inf_le_left
  have hj : W ≤ F.patch c j := inf_le_right
  have ai := hi.trans (F.patch_le c i)
  have aj := hj.trans (F.patch_le c j)
  apply (res_isUnit (F.form c i) hi).mul_left_cancel
  rw [F.res_denominator c i k hi, F.transition i j k W ai aj,
    F.res_form c i j W ai aj, mul_assoc, F.res_denominator c j k hj]

lemma glue_ratio (k : Fin t) :
    ∃ s : Γ(X,F.locus c), ∀ i,
      ringRes (F.patch_sub c i) s = F.ratio c i k := by
  exact (TopCat.Sheaf.existsUnique_gluing' X.sheaf (F.patch c) (F.locus c)
    (fun i => homOfLE (F.patch_sub c i)) le_rfl (fun i => F.ratio c i k)
    (F.compatible c k)).exists

def normalized (k : Fin t) : Γ(X,F.locus c) := (F.glue_ratio c k).choose

lemma res_normalized (i k : Fin t) :
    ringRes (F.patch_sub c i) (F.normalized c k) = F.ratio c i k :=
  (F.glue_ratio c k).choose_spec i

lemma basic_ratio (i k : Fin t) :
    X.basicOpen (F.ratio c i k) = F.patch c i ⊓ F.U k := by
  have e := congrArg X.basicOpen (F.denominator c i k)
  rw [Scheme.basicOpen_mul, X.basicOpen_of_isUnit (F.invertible c i),
    inf_eq_right.mpr (X.basicOpen_le _), basic_res, F.overlap, ← inf_assoc,
    inf_eq_left.mpr (F.patch_le c i)] at e
  exact e

lemma basic_normalized (k : Fin t) :
    X.basicOpen (F.normalized c k) = F.locus c ⊓ F.U k := by
  have h (i : Fin t) :
      F.patch c i ⊓ X.basicOpen (F.normalized c k) = F.patch c i ⊓ F.U k := by
    rw [← basic_res (F.patch_sub c i), F.res_normalized, F.basic_ratio]
  apply le_antisymm
  · refine le_inf (X.basicOpen_le _) ?_
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ F.locus c from X.basicOpen_le _ hx)
    exact ((show x ∈ F.patch c i ⊓ F.U k from (h i) ▸ ⟨hi, hx⟩)).2
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
    have e : x ∈ F.patch c i ⊓ F.U k := ⟨hi, hx.2⟩
    rw [← h] at e
    exact e.2

lemma combination :
    ∑ k, ringRes (show F.locus c ≤ ⊤ from le_top) (c k) * F.normalized c k = 1 := by
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf (F.patch c) (F.locus c)
    (fun i => homOfLE (F.patch_sub c i)) le_rfl
  intro i
  change ringRes (F.patch_sub c i) _ = ringRes (F.patch_sub c i) _
  apply (F.invertible c i).mul_left_cancel
  rw [map_sum, map_one, mul_one, Finset.mul_sum]
  conv_rhs => rw [form, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, ringRes_ringRes, ringRes_ringRes, F.res_normalized, mul_left_comm,
    F.denominator]

end Frame
end IsoComm.V23.FiberBound
