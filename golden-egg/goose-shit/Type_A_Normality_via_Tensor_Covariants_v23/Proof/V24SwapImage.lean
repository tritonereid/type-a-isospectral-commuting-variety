import Proof.V24SwapAssociated
import Proof.V23AtlasMain

/-! # Transport of the second McKay transform in Lemma 3.6

The second transform initially lives on the product with the two sets
of coordinates reversed. We apply direct image by the affine isomorphism
defined by the coordinate exchange. Equivalently one can compose that
isomorphism with the original projective map before deriving.
-/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Incidence
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def switchIso (n m : ℕ) : ambient m n ≅ ambient n m :=
  Scheme.Spec.mapIso (switch n m).toCommRingCatIso.op

lemma switchIso_hom (n m : ℕ) :
    (switchIso n m).hom = Spec.map (CommRingCat.ofHom (switch n m).toRingHom) := rfl

/-- The right derived direct image transported along exchange of coordinate blocks. -/
abbrev transported6 (n m : ℕ) :=
  (Swap.transport (switchIso n m)).obj (push6 m n)

/-- The same geometric input, now with target the product in the original order. -/
abbrev push6Swap (n m : ℕ) :=
  Affine.push (R:=ring n m) (pr₂ m n ≫ (switchIso n m).hom) (Geometric.six m n)

/-- Restriction of scalars in the model agrees with direct image by the affine isomorphism. -/
def identifyTransported6 (n m : ℕ) :
    object (model6Swap n m) ≅ transported6 n m :=
  Swap.associatedIso (A:=ring n m) (B:=ring m n) (switch n m).toCommRingCatIso
    (model6 m n).complex ≪≫
    (Swap.transport (switchIso n m)).mapIso (identify6 m n)

def transported6Iso (n m : ℕ) :
    transported6 n m ≅ push6Swap n m :=
  Swap.composite (switchIso n m) (pr₂ m n) (Geometric.six m n)

def identify6Swap (n m : ℕ) :
    object (model6Swap n m) ≅ push6Swap n m :=
  identifyTransported6 n m ≪≫ transported6Iso n m

end IsoComm.V23.Sheaves
