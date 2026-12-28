import Proof.V24TestPushStageReverse

/-!
# The reverse lifting step of Proposition 5.1

Any partial map from the covariants of Definition 2.3 to (5) extends if it
intertwines the two families of input operators. The extension is
unique among all lifts and still intertwines the input operators.
The proof uses the obstruction map and the vanishing on the entire
layer established from the quotient test sequence.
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

abbrev stageOp (r : ℕ) {k : Kind} (a : Layers.object n m k ⟶ Layers.object n m k) :=
  (Support.onOpen (Parts.U n m r)).map a

abbrev belowOp (r : ℕ) {k : Kind} (a : Layers.object n m k ⟶ Layers.object n m k) :=
  (forgetLayer n m r).map (stageOp r a)

variable (hr : 2 ≤ r) (v : partialObject n m r .covariants ⟶ partialObject n m r .transform)
    (hS : ∀ σ : Orderings m, belowOp r (covS n σ) ≫ v = v ≫ belowOp r (transformS n σ))
    (hQ : ∀ p : R n m, belowOp r (covQ p) ≫ v = v ≫ belowOp r (transformQ p))

include hr hS hQ

theorem obstruction_zero : Layers.obstruction hr v = 0 :=
  stage_reverse hr (Layers.obstruction hr v)
    (fun σ => Closed.obstruction_commutes (inc n m r)
      (Layers.upper n m hr .covariants) (Layers.lower n m hr .transform)
      v (stageOp r (covS n σ)) (stageOp r (transformS n σ)) (hS σ))
    (fun p => Closed.obstruction_commutes (inc n m r)
      (Layers.upper n m hr .covariants) (Layers.lower n m hr .transform)
      v (stageOp r (covQ p)) (stageOp r (transformQ p)) (hQ p))

theorem extension :
    ∃! u : term n m r .covariants ⟶ term n m r .transform, (forgetLayer n m r).map u = v :=
  (vanishing_iff hr v).mp (obstruction_zero hr v hS hQ)

theorem equivariant_extension :
    ∃! u : term n m r .covariants ⟶ term n m r .transform,
      (forgetLayer n m r).map u = v ∧
      (∀ σ : Orderings m, stageOp r (covS n σ) ≫ u = u ≫ stageOp r (transformS n σ)) ∧
      (∀ p : R n m, stageOp r (covQ p) ≫ u = u ≫ stageOp r (transformQ p)) := by
  obtain ⟨u, hu, unique⟩ := extension hr v hS hQ
  refine ⟨u, ⟨hu, ?_, ?_⟩, fun f hf => unique f hf.1⟩
  · intro σ
    apply lift_intertwines hr
    rw [hu]
    exact hS σ
  · intro p
    apply lift_intertwines hr
    rw [hu]
    exact hQ p


end IsoComm.V23.TestPush
