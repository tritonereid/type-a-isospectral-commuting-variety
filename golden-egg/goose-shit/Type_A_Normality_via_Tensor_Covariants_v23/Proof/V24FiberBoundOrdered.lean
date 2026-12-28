import Proof.V24FiberBoundCharts
import Proof.V23AtlasOrdered
import Proof.V19CxForms

/-!
# Linear charts on the ordered correspondence

The homogeneous ratios in the atlas agree with the rational determinant
ratios in each coordinate ring. An arbitrary complex linear form then
defines a chart of the kind used in the dimension estimate.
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


open V19.Cx V19.Hilb V19.Hilb.Glued V19.Hilb.Shrink
variable {n m : ℕ}

abbrev single (i : Fin (count n m)) := (uAtlas n m).opens i

abbrev readSingle (i : Fin (count n m)) := read (uAtlas n m) {i} (Finset.singleton_nonempty i)

lemma weight_eq (i j : Fin (count n m)) :
    FiberBound.ratio (uAtlas n m) i j = coord i j := by
  by_cases h : j = i
  · subst j
    rw [coord_self]
    simp [FiberBound.ratio, uAtlas, ofSubrings, Glued.weight]
  · simp [FiberBound.ratio, uAtlas, ofSubrings, Glued.weight, h, coord]

def determinant (i j : Fin (count n m)) : Γ(Glued.ordered n m,single i) :=
  (readSingle i).inv (coord i j)

lemma basic_determinant (i j : Fin (count n m)) :
    (Glued.ordered n m).basicOpen (determinant i j) = single i ⊓ single j := by
  unfold determinant
  rw [← weight_eq]
  exact basic_overlap (uAtlas n m) i j ((weight_eq i i).trans (coord_self i))

lemma determinant_transition (i j k : Fin (count n m))
    (W : (Glued.ordered n m).Opens) (hi : W ≤ single i) (hj : W ≤ single j) :
    ringRes hi (determinant i k) =
      ringRes hi (determinant i j) * ringRes hj (determinant j k) := by
  let C := uAtlas n m
  let D := ({i} : Finset (Fin (count n m))) ∪ {j}
  have ai := Finset.singleton_nonempty i
  have aj := Finset.singleton_nonempty j
  have ad : D.Nonempty := ai.mono Finset.subset_union_left
  have di : ({i} : Finset (Fin (count n m))) ⊆ D := Finset.subset_union_left
  have dj : ({j} : Finset (Fin (count n m))) ⊆ D := Finset.subset_union_right
  have hd : W ≤ domain C D ad := (le_inf hi hj).trans_eq (intersection C ai aj)
  have e : ringRes (C.range_le di ai ad) (determinant i k) =
      ringRes (C.range_le di ai ad) (determinant i j) *
      ringRes (C.range_le dj aj ad) (determinant j k) := by
    apply (ConcreteCategory.bijective_of_isIso (read C D ad).hom).1
    rw [map_mul, read_res C di, read_res C di, read_res C dj]
    unfold determinant readSingle
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    exact Subtype.ext (rat_rat i j k).symm
  have w := congrArg (ringRes hd) e
  rw [map_mul, ringRes_ringRes, ringRes_ringRes, ringRes_ringRes] at w
  exact w

def orderedFrame (n m : ℕ) : Frame (Glued.ordered n m) (count n m) where
  U := single
  affine i := isAffineOpen_opensRange ((uAtlas n m).chartMap {i} (Finset.singleton_nonempty i))
  coord := determinant
  overlap := basic_determinant
  transition := determinant_transition

def coefficientsOnSource (c : Fin (count n m) → ℂ) :
    Fin (count n m) → Γ(Glued.ordered n m,⊤) :=
  fun j => coeff (pr₂ n m) ⊤ (algebraMap ℂ (R n m) (c j))

lemma coeff_chart (i : Fin (count n m)) (s : R n m) :
    (readSingle i).hom (ringRes (show single i ≤ ⊤ from le_top) (coeff (pr₂ n m) ⊤ s)) =
      algebraMap (R n m) (chart i) s :=
  scalar_sections (orderedMap_pr₂ {i} (Finset.singleton_nonempty i)) _ _ s

lemma form_chart (i : Fin (count n m)) (c : Fin (count n m) → ℂ) :
    (readSingle i).hom ((orderedFrame n m).form (coefficientsOnSource c) i) =
      form 1 i c := by
  simp only [Frame.form, orderedFrame, coefficientsOnSource, map_sum, map_mul,
    determinant, Iso.inv_hom_id_apply, form, Compress.combination, coordinates, pow_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· * coord i k) (coeff_chart i (algebraMap ℂ (R n m) (c k)))

end IsoComm.V23.FiberBound
