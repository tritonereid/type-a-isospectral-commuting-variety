import Proof.V19DepthNorm
import Proof.V19DepthCov

/-! # Flatness over the ordered second coordinates, before and after normality -/

noncomputable section
namespace IsoComm.V23.Triples
open V19 MvPolynomial Points
open scoped Classical
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

/-- The simultaneous flatness statements used in Lemma 4.11. -/
theorem input913 (n m : ℕ) :
    Module.Flat (V19.Y n) (Norm n) ∧ Module.Flat (V19.Y n) (V19.cov n m) :=
  ⟨V19.Depth.flat_norm n, V19.cov_flat n m⟩

end IsoComm.V23.Triples
