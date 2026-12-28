import Proof.V19DepthLemma45

/-! # Depth along an entire diagonal stratum, Definitions 4.4 and 4.5 and Lemma 4.11 -/

noncomputable section
namespace IsoComm.V23
open V19 V19.Cx V19.Stratum
open scoped Classical

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

/-- Infimum over all scheme points of the stratum, using the localized
diagonal ideal at each point. The empty infimum is infinity. -/
def depthOn (M : Type) [AddCommGroup M] [Module (Coloring.TestPoly n m) M] : ℕ∞ :=
  ⨅ x : s.locus, s.alongDepth x.val.asIdeal M

lemma depthOn_ge (d : ℕ) :
    (s.bound d : ℕ∞) ≤ depthOn s (term n m d) :=
  le_iInf fun x => s.bound_alongDepth d x.val x.property

/-- Lemma 4.11, also valid without a mixed collision, in every degree. -/
theorem lemma411 (d : ℕ) :
    (↑(s.rank - d) : ℕ∞) ≤ depthOn s (term n m d) ∧
    (Function.Injective s.z →
      (↑(2 * (s.rank - d)) : ℕ∞) ≤ depthOn s (term n m d)) := by
  refine ⟨le_trans (Nat.cast_le.mpr s.le_bound) (depthOn_ge s d),fun hz => ?_⟩
  rw [← s.bound_of_inj hz]
  exact depthOn_ge s d

end IsoComm.V23
