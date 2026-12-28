import Proof.V24TestPushLift

/-!
# Averaging on the entire rank layer

The stronger upper bound of Lemma 4.7 for the fixed cube is a
condition at stalks. Every point of a rank layer belongs to its own
prime stratum. The resulting uniform bound applies to the invariant
object of the action on the whole layer.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Stratum V19.Hilb V19.Hilb.Glued
open V19.Hilb.External V19.Hilb.Compare
open Layers Comparison
variable {n m r : ℕ}

theorem piece {α : Type} [DecidableEq α] (s : Stratum n m α) (hr : 2 ≤ s.rank) :
    Closed.Upper (Parts.inclusion s) (layer s (fixedPlus n m)) ((s.rank:ℤ)-1) :=
  fun a ha => (invariants_zero s hr a ha).of_iso (openComparison s (fixedPlus n m) a).symm

theorem stage_upper (n m : ℕ) (hr : 2 ≤ r) :
    Closed.Upper (inc n m r) (onStage r (fixedPlus n m)) ((r:ℤ)-1) := by
  apply (Closed.upper_iff _ _ _).mpr
  intro a ha y hy
  obtain ⟨p,hp⟩ : ∃ p : Ambient n m, prime y = p := ⟨_,rfl⟩
  have eq : (PrimeStratum p.asIdeal).rank = r := by
    rw [← hp]
    exact (at_closed (by omega) y).mp hy
  subst r
  exact (Closed.upper_iff _ _ _).mp (piece (PrimeStratum p.asIdeal) hr) a ha y
    (in_range _ _ (by rw [hp]; rfl))

abbrev stageFunctor (n m r : ℕ) :=
  Support.onOpen (Parts.U n m r) ⋙ DerivedCategory.Plus.ι ⋙
    homologyFunctor _ ((r:ℤ)-1) ⋙ Ringed.pull (inc n m r)

abbrev stageSource (n m r : ℕ) :=
  Closed.inDegree (inc n m r) (term n m r .covariants) ((r:ℤ)-1)

abbrev fromOp (r : ℕ) {k : Kind} (a : Layers.object n m k ⟶ Layers.object n m k) :=
  Closed.fromAction (inc n m r) ((Support.onOpen (Parts.U n m r)).map a) ((r:ℤ)-1)

def stageReynolds (n m r : ℕ) :
    Fixed.Reynolds (fun σ : Orderings m => fromOp r (covS n σ))
      ((stageFunctor n m r).obj (fixedPlus n m)) :=
  (liftedReynolds n m).map (stageFunctor n m r)

theorem stage_average_zero (n m : ℕ) (hr : 2 ≤ r) :
    (stageReynolds n m r).proj ≫ (stageReynolds n m r).incl = 0 := by
  rw [(stage_upper n m hr _ le_rfl).eq_of_tgt (stageReynolds n m r).proj 0, zero_comp]


end IsoComm.V23.TestPush
