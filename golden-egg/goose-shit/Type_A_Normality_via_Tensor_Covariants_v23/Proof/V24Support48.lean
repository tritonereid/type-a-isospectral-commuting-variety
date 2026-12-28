import Proof.V24BundlePush
import Proof.V24HyperSheaf
import Proof.V24FlatMain

/-! # Lemma 4.8 for arbitrary finite locally free sheaves

The object is the actual derived direct image from the ordered Hilbert
scheme. Pullback along the first projection is exact. Sections with support
are derived in all sheaves of modules and evaluated at every point of the
stratum. This proof works for any subset of the marked factors.
-/

noncomputable section
namespace IsoComm.V23.Bundles
open AlgebraicGeometry CategoryTheory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Affine.Descent
open V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth V19.Cx V19.Cech V19.Cech.Direct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 780000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {α : Type*} [DecidableEq α] (s : Stratum n m α)
variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType] (J : Finset (Fin n))

theorem lemma48_at (a : ℤ) (ha : a < s.rank) (x : PrimeSpectrum (R n m)) :
    IsZero (Support.supportedH (R := CommRingCat.of (R n m)) x s.diagonal a (pushPlus M J)) :=
  Support.supported_zero (R:=CommRingCat.of (R n m)) x s.diagonal a
    ((bundle M).transform J) _ (pushIso M J)
    ((s.bundle_lower x.asIdeal (bundle M) J).vanish a ha)

theorem lemma48 (a : ℤ) (ha : a < s.rank) :
    ∀ x : s.locus, IsZero (Support.supportedH (R := CommRingCat.of (R n m))
      x.val s.diagonal a (pushPlus M Finset.univ)) :=
  fun x => lemma48_at s M Finset.univ a ha x.val

end IsoComm.V23.Bundles
