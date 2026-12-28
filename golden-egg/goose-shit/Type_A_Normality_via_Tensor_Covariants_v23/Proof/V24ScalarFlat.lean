import Proof.V24ScalarProduct
import Proof.V24ScalarDescent

/-! # The faithfully flat projection onto the trace-zero image -/

noncomputable section
namespace IsoComm.V23.Scalars
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
variable {n : ℕ}

abbrev overSL (hn : 0 < n) : Algebra (slRing n) (glRing n) :=
  (projection hn).toAlgebra

def linearProduct (hn : 0 < n) :
    letI := overSL hn
    MvPolynomial Bool (slRing n) ≃ₗ[slRing n] glRing n :=
  letI := overSL hn
  { (product hn).toRingEquiv.toAddEquiv with
    map_smul' := fun a p => by
      change product hn (a • p) = a • (product hn p)
      rw [Algebra.smul_def,Algebra.smul_def,map_mul]
      rfl }

theorem faithfullyFlat (hn : 0 < n) :
    letI := overSL hn
    Module.FaithfullyFlat (slRing n) (glRing n) :=
  letI := overSL hn
  have := sl_domain hn
  Module.FaithfullyFlat.of_linearEquiv (slRing n) (MvPolynomial Bool (slRing n)) (linearProduct hn).symm

theorem normal_down (hn : 0 < n) (h : NormalStalks (glRing n)) : NormalStalks (slRing n) := by
  let := overSL hn
  have := sl_domain hn
  have := faithfullyFlat hn
  have := normalStalks_iff.mp h
  exact normalStalks_iff.mpr (descent (slRing n) (glRing n))

end IsoComm.V23.Scalars
