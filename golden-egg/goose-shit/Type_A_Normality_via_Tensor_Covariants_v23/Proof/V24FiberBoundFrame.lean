import Proof.V19CxSections
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Affine charts with projective coordinate ratios

A linear form in the homogeneous coordinates is represented on each
chart by a regular function. Its nonvanishing locus agrees with the
corresponding basic open on that chart.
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

lemma basic_res {U V : X.Opens} (h : V ≤ U) (s : Γ(X,U)) :
    X.basicOpen (ringRes h s) = V ⊓ X.basicOpen s :=
  X.basicOpen_res s (homOfLE h).op

lemma res_isUnit {U V : X.Opens} (s : Γ(X,U)) (h : V ≤ X.basicOpen s) :
    IsUnit (ringRes (h.trans (X.basicOpen_le s)) s) := by
  have hs : IsUnit (ringRes (X.basicOpen_le s) s) :=
    X.toRingedSpace.isUnit_res_basicOpen s
  rw [← ringRes_ringRes]
  exact hs.map (ringRes h)

/-- Local data for the ratios of homogeneous coordinates on the source. -/
structure Frame (X : Scheme.{0}) (t : ℕ) where
  U : Fin t → X.Opens
  affine : ∀ i, IsAffineOpen (U i)
  coord : ∀ i, Fin t → Γ(X,U i)
  overlap : ∀ i j, X.basicOpen (coord i j) = U i ⊓ U j
  transition : ∀ (i j k : Fin t) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
    ringRes hi (coord i k) = ringRes hi (coord i j) * ringRes hj (coord j k)

namespace Frame

variable (F : Frame X t) (c : Fin t → Γ(X,⊤))

def form (i : Fin t) : Γ(X,F.U i) :=
  ∑ k, ringRes (show F.U i ≤ ⊤ from le_top) (c k) * F.coord i k

abbrev patch (i : Fin t) := X.basicOpen (F.form c i)

def locus : X.Opens := ⨆ i, F.patch c i

lemma patch_le (i : Fin t) : F.patch c i ≤ F.U i := X.basicOpen_le _

lemma patch_sub (i : Fin t) : F.patch c i ≤ F.locus c := le_iSup _ i

lemma res_form (i j : Fin t) (W : X.Opens) (hi : W ≤ F.U i) (hj : W ≤ F.U j) :
    ringRes hi (F.form c i) =
      ringRes hi (F.coord i j) * ringRes hj (F.form c j) := by
  simp only [form, map_sum, map_mul, ringRes_ringRes, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [F.transition i j k W hi hj, mul_left_comm]

lemma patch_inter (i j : Fin t) :
    F.patch c i ⊓ F.U j = F.U i ⊓ F.patch c j := by
  let W := F.U i ⊓ F.U j
  have hi : W ≤ F.U i := inf_le_left
  have hj : W ≤ F.U j := inf_le_right
  have hu : IsUnit (ringRes hi (F.coord i j)) :=
    res_isUnit _ (F.overlap i j).ge
  have e := congrArg X.basicOpen (F.res_form c i j W hi hj)
  rw [basic_res, Scheme.basicOpen_mul, X.basicOpen_of_isUnit hu,
    inf_eq_right.mpr (X.basicOpen_le _), basic_res] at e
  change (F.U i ⊓ F.U j) ⊓ F.patch c i = (F.U i ⊓ F.U j) ⊓ F.patch c j at e
  rw [inf_right_comm, inf_eq_right.mpr (F.patch_le c i), inf_assoc,
    inf_eq_right.mpr (F.patch_le c j)] at e
  exact e

lemma locus_inter (i : Fin t) :
    F.locus c ⊓ F.U i = F.patch c i := by
  apply le_antisymm
  · intro x h
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h.1
    have e : x ∈ F.patch c j ⊓ F.U i := ⟨hj, h.2⟩
    rw [F.patch_inter] at e
    exact e.2
  · exact le_inf (F.patch_sub c i) (F.patch_le c i)

end Frame
end IsoComm.V23.FiberBound
