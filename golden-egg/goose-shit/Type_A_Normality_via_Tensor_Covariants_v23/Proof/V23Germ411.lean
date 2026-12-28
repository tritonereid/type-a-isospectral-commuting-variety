import Proof.V23Regular
import Proof.V23Germ410

/-! # Regular-sequence depth for the actual sheaf stalks -/

noncomputable section
namespace IsoComm.V23.Sheaves
open V19 V19.Hyper V19.Cx V19.Hilb V19.Hilb.External V19.Hilb.Compare
open AlgebraicGeometry CategoryTheory DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α) (d : ℕ)

open Stratum
def germDepth :=
  ⨅ x : s.locus, sequenceDepth (s.stalkIdeal x.val.asIdeal)
    (ModuleCat.of (localRing x.val) (atTerm x.val d))

omit [DecidableEq α] in
theorem depth_at (x : s.locus) :
    sequenceDepth (s.stalkIdeal x.val.asIdeal) (ModuleCat.of (localRing x.val) (atTerm x.val d)) =
      s.alongDepth x.val.asIdeal (term n m d) := by
  have : Module.Finite (R n m) (term n m d) := finite_term n m d
  have : Module.Finite (localRing x.val) (atTerm x.val d) :=
    Module.Finite.equiv (readTerm x.val d)
  have hi : s.stalkIdeal x.val.asIdeal ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (s.stalkIdeal_le_maximal _ ((show (PrimeStratum x.val.asIdeal).diagonal =
        s.diagonal from x.property).symm.le.trans (prime_diagonal_le _)))
  rw [sequenceDepth_eq _ hi _]
  exact Ideal.depth_eq_of_linearEquiv _ (readTerm x.val d).symm

omit [DecidableEq α] in
theorem germDepth_eq : germDepth s d = depthOn s (term n m d) :=
  iInf_congr (depth_at s d)

theorem lemma411 :
    (↑(s.rank - d) : ℕ∞) ≤ germDepth s d ∧
    (Function.Injective s.z → (↑(2 * (s.rank - d)) : ℕ∞) ≤ germDepth s d) := by
  rw [germDepth_eq]
  exact V23.lemma411 s d

end IsoComm.V23.Sheaves
