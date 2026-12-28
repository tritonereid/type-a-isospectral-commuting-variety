import Proof.V24SingleMarkPush
import Proof.V24SingleMarkDrop
import Proof.V24SingleMarkBaseChange
import Proof.V24SwapImage

/-!
# The full tensor product restricted to the open

The given open may be further shrunk, in particular by intersecting
with the layer in Definition 4.3. The isomorphism over this open
uses the restriction of the geometric map dropping factors.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


open Scheme.Modules

variable {V : (Spec (targetRing n m)).Opens}

abbrev transformDrop (n : ℕ) (h : D ⊆ E) :
    productTransform n E ⟶ productTransform n D :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (projection n m)) (dropMap n h)

theorem transformDrop_iso (h : D ⊆ E) (hV : V ≤ awayFromOthers n D) :
    IsIso ((restrictDerived V).map (transformDrop n h)) :=
  push_local _ _ _ (drop_on_open h hV)

def restrictToMarks (h : D ⊆ E) (hV : V ≤ awayFromOthers n D) :
    (restrictDerived V).obj (productTransform n E) ≅
      (restrictDerived V).obj (productTransform n D) :=
  have := transformDrop_iso h hV
  asIso ((restrictDerived V).map (transformDrop n h))

def openPush (i : Fin m) (hV : V ≤ awayFromOthers n {i}) :
    (restrictDerived V).obj (Sheaves.push6Swap n m) ≅
      (singleFunctor _ 0).obj ((diagonalIdeal n i).restrict V.ι) :=
  restrictToMarks (Finset.subset_univ _) hV ≪≫
    (restrictDerived V).mapIso (onePush n i).symm ≪≫
    ((restrictFunctor V.ι).mapDerivedCategorySingleFunctor 0).app _


end IsoComm.V23.SingleMark
