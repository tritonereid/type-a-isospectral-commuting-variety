import Proof.V24TestPushStageMono

/-!
# Vanishing of equivariant morphisms on the whole rank layer

This result uses neither the previously constructed comparison
isomorphism nor a chosen normalization of a partial comparison.
The morphism is arbitrary subject to input equivariance.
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

abbrev stageTarget (n m r : ℕ) :=
  (Ringed.localCohomology (inc n m r) r).obj (term n m r .transform)

abbrev toOp (r : ℕ) {k : Kind} (a : Layers.object n m k ⟶ Layers.object n m k) :=
  (Ringed.localCohomology (inc n m r) r).map ((Support.onOpen (Parts.U n m r)).map a)

theorem stage_reverse (hr : 2 ≤ r) (u : stageSource n m r ⟶ stageTarget n m r)
    (hS : ∀ σ : Orderings m, fromOp r (covS n σ) ≫ u = u ≫ toOp r (transformS n σ))
    (hQ : ∀ p : R n m, fromOp r (covQ p) ≫ u = u ≫ toOp r (transformQ p)) : u = 0 :=
  operator_criterion (stageF n m r) (stageReynolds n m r) u hS
    (stage_upper n m hr _ le_rfl) (stage_mono hr n m)
      (fun p => ⟨fromOp r (covQ p),(hQ p).symm⟩)


end IsoComm.V23.TestPush
