import Proof.V24SingleMarkFirst

/-! # The full calculation with the spectator coordinates first -/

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


attribute [local instance] Swap.pushEquivalence

abbrev firstTransform (n : ℕ) (D : Finset (Fin m)) :=
  IsoComm.V23.Affine.push (pr₂ m n) (productSheaf n D)

lemma undo (n m : ℕ) : projection n m ≫ (Sheaves.switchIso n m).inv = pr₂ m n := by
  change (pr₂ m n ≫ (Sheaves.switchIso n m).hom) ≫ (Sheaves.switchIso n m).inv = _
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]

def undoTransform (n : ℕ) (D : Finset (Fin m)) :
    (Swap.transport (Sheaves.switchIso n m).symm).obj (productTransform n D) ≅
      firstTransform n D :=
  Swap.composite (Sheaves.switchIso n m).symm (projection n m) (productSheaf n D) ≪≫
    eqToIso (congrArg (fun p => IsoComm.V23.Affine.push (R := targetRing m n) p
      (productSheaf n D)) (undo n m))

def firstOnePush (n : ℕ) (i : Fin m) :
    (singleFunctor _ 0).obj (firstIdeal n i) ≅ firstTransform n {i} :=
  (singleFunctor _ 0).mapIso (firstIdealIso n i) ≪≫
    ((Scheme.Modules.pushforward (Sheaves.switchIso n m).symm.hom).mapDerivedCategorySingleFunctor
      0).symm.app (diagonalIdeal n i) ≪≫
    (Swap.transport (Sheaves.switchIso n m).symm).mapIso (onePush n i) ≪≫
    undoTransform n {i}

variable {V : (Spec (targetRing m n)).Opens}

abbrev firstDrop (n : ℕ) (h : D ⊆ E) :
    firstTransform n E ⟶ firstTransform n D :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (pr₂ m n)) (dropMap n h)

lemma firstDrop_iso (h : D ⊆ E) (hV : V ≤ firstOpen n D) :
    IsIso ((restrictDerived V).map (firstDrop n h)) := by
  apply push_local (pr₂ m n) V (dropMap n h)
  apply on_open
  intro x hx
  exact drop_at_stalk h x (hV hx)

def firstOpenPush (i : Fin m) (hV : V ≤ firstOpen n {i}) :
    (restrictDerived V).obj (Sheaves.push6 m n) ≅
      (singleFunctor _ 0).obj ((firstIdeal n i).restrict V.ι) :=
  have := firstDrop_iso (Finset.subset_univ _) hV
  asIso ((restrictDerived V).map (firstDrop n
    (Finset.subset_univ ({i} : Finset (Fin m))))) ≪≫
    (restrictDerived V).mapIso (firstOnePush n i).symm ≪≫
    ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategorySingleFunctor 0).app _


end IsoComm.V23.SingleMark
