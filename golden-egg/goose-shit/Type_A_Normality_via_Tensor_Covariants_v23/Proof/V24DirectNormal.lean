import Proof.V24BaseOpenMain
import Proof.V24FiberBoundLast
import Proof.V24RepApplication

/-! # From the independent extension on the first open to normality -/

noncomputable section
namespace IsoComm.V23.DirectProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 95000
open V19.Cx V19.Hilb V19.Hilb.Glued V19.Hilb.Compare Sheaves
variable {n m : ℕ}

/-- Choose the unique compatible extension of the map defined by orderings on U₁. -/
def extension (hn : 1 ≤ n + m) :=
  (BaseOpen.direct_extension (n:=n) (m:=m) hn).exists.choose

theorem initial (hn : 1 ≤ n + m) :
    (Induction.here n m 1).mapIso (extension hn) = BaseOpen.directFirst n m :=
  (BaseOpen.direct_extension (n:=n) (m:=m) hn).exists.choose_spec.1

theorem compatible (hn : 1 ≤ n + m) :
    Induction.compatible (k:=.covariants) (l:=.transform)
      (𝟭 (Induction.ambient n m)) (extension hn).hom :=
  (BaseOpen.direct_extension (n:=n) (m:=m) hn).exists.choose_spec.2

def geometric (hn : 1 ≤ n + m) : covariants n m ≅ push5 n m :=
  DerivedCategory.Plus.ι.mapIso (extension hn)

/-- The top differential is surjective by the fiber estimate and extension by layers. -/
theorem surjective (n m : ℕ) : Function.Surjective ((covCube n (m+1)).d m) :=
  Last.surj_of_isZero _
    (FiberBound.affine_top_of_iso (geometric (n:=n) (m:=m+1) (by omega)) (Nat.succ_pos _))

attribute [local instance] V19.normAlg V19.normMod

theorem entries (n : ℕ) : Cov.EntrySpanning (rho n) := by
  have e := (RationalGL.normalization n).2
  rw [entries_eq] at e
  exact e

theorem normal (n : ℕ) : IsIntegrallyClosed (Coord n) :=
  normal_of_top (entries n) fun m => Last.top_of_surj (surjective n m)

end IsoComm.V23.DirectProof
