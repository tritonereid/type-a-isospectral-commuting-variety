import Proof.V19CxTensorFixed
import Proof.V19CxModelDerived
import Proof.V23Invariant

/-!
# Both invariant comparisons for the exterior tensor products
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000


open Cx Incidence CategoryTheory DerivedCategory Hyper
open IsoComm.V23
attribute [local instance] HasDerivedCategory.standard

abbrev model6 (n m : ℕ) := plainModel m (Finset.univ : Finset (Fin n))

abbrev model6Swap (n m : ℕ) :=
  Reindex.change (switch n m) (model6 m n).complex

def swapDerived (n m : ℕ) :
    image (model6Swap n m) ≅ image (Symmetric.G n m) :=
  (imageFunctor _).mapIso
    (((Reindex.res (switch n m)).mapHomologicalComplex (ComplexShape.up ℕ)).mapIso (formula6 m n))

theorem tensorLemma36 (n m : ℕ) [NeZero n] :
    Nonempty (image (tensorFixedComplex m (Finset.univ : Finset (Fin n))) ≅
      image (model6 n m).complex) ∧
    Nonempty (image (fixedCube n m).complex ≅ image (model6Swap n m)) ∧
    BoundedCoherent (image (model6 n m).complex) m ∧
    BoundedCoherent (image (model6Swap n m)) m :=
  ⟨⟨(imageFunctor _).mapIso (tensorInvariantIso m _)⟩,
    ⟨Symmetric.fromFixed n m ≪≫ (swapDerived n m).symm⟩,
    (plain_coherent n m).transfer (model6 n m).derived.symm,
    (Symmetric.coherent n m).transfer (swapDerived n m).symm⟩

end IsoComm.V19.Hilb.External

