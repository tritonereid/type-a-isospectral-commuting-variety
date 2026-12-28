import Proof.V19DepthModBundle
import Proof.V19CxBundleSupport

/-! # Lemma 4.8 for actual finite locally free sheaves on the Hilbert scheme -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open TensorProduct Smooth
variable {n m : ℕ} {S T V : Finset (Fin (count n m))}

open Hyper External
attribute [local instance] HasDerivedCategory.standard
variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]

/-- In particular the local-cohomology estimate applies to every finite
locally free sheaf, with the genuine affine section restriction maps. -/
theorem tensorLemma48 {α : Type*} [DecidableEq α] (s : Stratum n m α)
    (J : Finset (Fin n)) (P : Ideal (R n m)) [P.IsPrime] (i : ℤ) (hi : i < s.rank) :
    IsZero (localH (s.stalkIdeal P) i (image (stalk P (bundleComplex (bundle M) J)))) :=
  External.tensorLemma48 s (bundle M) J P i hi

end IsoComm.V19.Hilb.Affine
