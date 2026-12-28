import Proof.V24ForwardAway
import Proof.V24ForwardAction

/-! # The zero trace and the locus of the critical source for (5) -/

noncomputable section
namespace IsoComm.V23.Forward
open V19 V19.Cx V19.Hilb V19.Hilb.Compare V19.Hilb.External V19.Hyper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 95000
variable {n m : ℕ}

open V19.Stratum Parts Layers
variable {r : ℕ} {k l : Layers.Kind}

open Sheaves Scheme.Modules

def change (n m r : ℕ) :
    DerivedCategory.Plus.ι ⋙ restr n m r ≅ Support.onOpen (U n m r) ⋙
      DerivedCategory.Plus.ι ⋙ homologyFunctor _ ((r : ℤ)-1) ⋙ Ringed.pull (inc n m r) :=
  Functor.isoWhiskerRight (Integral.exactIso (restrictFunctor (U n m r).ι))
    (homologyFunctor _ ((r : ℤ)-1) ⋙ Ringed.pull (inc n m r))

def sourceIso (n m r : ℕ) :
    (restr n m r).obj (push5 n m) ≅ source n m r .transform :=
  (change n m r).app (Comparison.transformPlus n m)

theorem source_nat (n r : ℕ) (σ : Orderings m) :
    (restr n m r).map (geometricS n σ) ≫ (sourceIso n m r).hom =
      (sourceIso n m r).hom ≫ fromOp r (transformS n σ) :=
  (change n m r).hom.naturality (transformS n σ)

theorem source_trace (n m : ℕ) (hr : 2 ≤ r) :
    (∑ σ : Orderings m, fromOp r (transformS n σ)) = 0 := by
  rw [← cancel_epi (sourceIso n m r).hom,Preadditive.comp_sum,comp_zero]
  simp only [← source_nat,← Preadditive.sum_comp,restricted_trace n m hr,zero_comp]

variable (w : closed n m r)
open Page.Layer

def germIso (w : closed n m r) :
    Upper.ambientH (ambient n m) ((r:ℤ)-1) ⋙
      Upper.stalk (X:=(ambient n m).toTopCat) (p w) ≅
    restr n m r ⋙ SheafOfModules.toSheaf (Ringed.ring (inc n m r)) ⋙
      Upper.stalk (X:=(closed n m r).toTopCat) w :=
  Upper.readStalk (ambient n m) (U n m r).ι.base (inc n m r).base ((r:ℤ)-1) w ≪≫
    Functor.isoWhiskerRight
      (Ringed.restrictedForget (U n m r).ι (inc n m r) ((r:ℤ)-1)).symm (Upper.stalk w)

/-- This includes components with no mixed equality. -/
theorem source_zero (hr : 2 ≤ r) (h : ¬ Distinct w) :
    IsZero ((Ringed.atPoint (inc n m r) w).obj (source n m r .transform)) := by
  refine IsZero.of_iso ?_ ((Ringed.atPoint (inc n m r) w).mapIso (sourceIso n m r).symm)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ((germIso w).app (push5 n m)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp ?_
  have ha : (PrimeStratum (p w).asIdeal).rank = (r-1)+1 := by
    rw [Page.Layer.rank w (by omega)]
    omega
  change Subsingleton ↥((Upper.ambientH (ambient n m) ((r:ℤ)-1) ⋙
    Upper.stalk (X:=(ambient n m).toTopCat) (p w)).obj (push5 n m))
  rw [show (r:ℤ)-1 = ((r-1 : ℕ) : ℤ) by omega]
  exact absent (p w) _ (by omega) ha h

end IsoComm.V23.Forward
