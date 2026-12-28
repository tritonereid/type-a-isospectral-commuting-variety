import Proof.V24FixedRealize
import Proof.V24SwapMain

/-!
# Fixed parts of the two geometric derived objects in Lemma 3.6

The operator on the first derived direct image is the derived pushforward
of the action on the dual Procesi factor from Definition 3.5. The square
intertwining this operator with its Čech realization follows from the
naturality of the geometric pushforward comparison. On the other side the
input action is induced directly by permutation of the input slots.
-/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 125000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

/-- Equivariance of the comparison with the actual derived direct image. -/
theorem identify5_S (n : ℕ) (σ : Orderings m) :
    tensorSMap n σ ≫ (identify5 n m).hom =
      (identify5 n m).hom ≫ geometricS n σ :=
  Affine.pushComparison_natural (presentation5 n m) (respectsS n σ)

/-- The termwise invariant tensor complex represents the derived fixed part. -/
def geometricFixed (n m : ℕ) : Fixed.Reynolds (geometricS (m := m) n)
    (object (tensorFixedComplex m (Finset.univ : Finset (Fin n)))) :=
  (tensorFixed n m).transport (identify5 n m) (identify5_S n)

/-- The first invariant identification, obtained by evaluation at one. -/
def fixedToSix (n m : ℕ) :
    object (tensorFixedComplex m (Finset.univ : Finset (Fin n))) ≅ push6 n m :=
  (toSheaves (ring n m)).mapIso (tensorInvariantIso m (Finset.univ : Finset (Fin n))) ≪≫
    identify6 n m

/-- The second invariant identification, by polarization and the polygraph
comparison, followed by the actual geometric pushforward with exchanged blocks. -/
def fixedToSixSwap (n m : ℕ) [NeZero n] :
    object (fixedCube n m).complex ≅ push6Swap n m :=
  Affine.sendIso (R := ring n m) (Symmetric.fromFixed n m ≪≫ (swapDerived n m).symm) ≪≫
    identify6Swap n m

/-- The first transform in (6) is a split fixed part of (5). -/
def push6Fixed (n m : ℕ) : Fixed.Reynolds (geometricS (m := m) n) (push6 n m) :=
  (geometricFixed n m).change (fixedToSix n m).symm

/-- The second transform in (6) is a split fixed part of the covariant complex. -/
def push6SwapFixed (n m : ℕ) [NeZero n] :
    Fixed.Reynolds (covariantS (m := m) n) (push6Swap n m) :=
  (covariantFixed n m).change (fixedToSixSwap n m).symm

/-- The symmetric group action obtained from the geometric endomorphisms. -/
def geometricAction (n m : ℕ) : Orderings m →* CategoryTheory.End (push5 n m) :=
  (geometricFixed n m).action.hom

/-- The symmetric group action on the derived complex of covariants. -/
def covariantAction (n m : ℕ) : Orderings m →* CategoryTheory.End (covariants n m) :=
  (covariantFixed n m).action.hom

theorem geometricAction_apply (n : ℕ) (σ : Orderings m) :
    (geometricAction n m σ).asHom = geometricS n σ := rfl

theorem covariantAction_apply (n : ℕ) (σ : Orderings m) :
    (covariantAction n m σ).asHom = operator (permute n σ).map := rfl

theorem push6Fixed_incl (n m : ℕ) :
    (push6Fixed n m).incl = (fixedToSix n m).inv ≫ (tensorFixed n m).incl ≫
      (identify5 n m).hom := rfl

theorem push6SwapFixed_incl (n m : ℕ) [NeZero n] :
    (push6SwapFixed n m).incl = (fixedToSixSwap n m).inv ≫ (covariantFixed n m).incl := rfl

end IsoComm.V23.Sheaves
