import Proof.V23GeometricModels
import Proof.V23AtlasOrdered
import Proof.V23AtlasSheaf
import Proof.V23SheafMain

/-! # The actual derived direct images in (5) and (6) -/
noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 115000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ}

def presentation5 (n m : ℕ) :
    Atlas.Presentation (overOrdered n m) (Geometric.five n m) (model5 n m) :=
  twistPresentation _ (fun _ hs => Geometric.fiveChart hs) Geometric.five_natural

def presentation6 (n m : ℕ) :
    Atlas.Presentation (overOrdered n m) (Geometric.six n m) (model6 n m) :=
  plainPresentation _ (fun _ hs => Geometric.sixChart hs) Geometric.six_natural

theorem respectsS (n : ℕ) (σ : Orderings m) :
    (presentation5 n m).Respects (inputS Finset.univ σ) (Geometric.perm n σ) := by
  intro i x
  refine (Geometric.five_perm i.property σ (x ⟨i.property⟩)).trans ?_
  exact congrArg (Geometric.fiveChart i.property) (tensorS_apply i.property Finset.univ σ x).symm

theorem respectsQ (p : R n m) :
    (presentation5 n m).Respects (inputQ Finset.univ p) (Geometric.poly p) := by
  intro i x
  refine (Geometric.five_poly i.property p (x ⟨i.property⟩)).trans ?_
  exact congrArg (Geometric.fiveChart i.property) (tensorQ_apply i.property Finset.univ p x).symm

abbrev push5 (n m : ℕ) := Affine.push (pr₂ n m) (Geometric.five n m)
abbrev push6 (n m : ℕ) := Affine.push (pr₂ n m) (Geometric.six n m)

def identify5 (n m : ℕ) : formula n m ≅ push5 n m := Affine.pushComparison (presentation5 n m)
def identify6 (n m : ℕ) : object (model6 n m).complex ≅ push6 n m :=
  Affine.pushComparison (presentation6 n m)

end IsoComm.V23.Sheaves
