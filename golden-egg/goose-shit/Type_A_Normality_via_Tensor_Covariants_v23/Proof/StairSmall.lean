import Proof.StairComplete
import Proof.StairSorted
import Proof.PathClusters

/-!
# Reduction of triangular existence to one three-column family
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a b : Idx n m} {i j : Fin n}


theorem realize_two (m d : ℕ) (a : Idx 2 m) (ha : Balanced d a) : Realize d a := by
  refine realize_of_first_zero ?_ a ha
  intro b h0 hb
  refine realize_monotone hb ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def ThreeCases : Prop :=
  ∀ m d (a : Idx 3 m), Balanced d a → a.1 0 = 0 → a.1 2 < a.1 1 → Realize d a

theorem realize_three (h : ThreeCases) (m d : ℕ) (a : Idx 3 m) (ha : Balanced d a) :
    Realize d a := by
  refine realize_of_first_zero ?_ a ha
  intro b h0 hb
  rcases lt_or_ge (b.1 2) (b.1 1) with hlt|hle
  · exact h m d b hb h0 hlt
  refine realize_monotone hb ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem sharp_of_three (h : ThreeCases) (ha : Balanced d a) : Sharp d a :=
  Clusters.sharp (clusters_of_three realize_two (realize_three h)) ha

end IsoComm.Chart.Stair.ModulePath
