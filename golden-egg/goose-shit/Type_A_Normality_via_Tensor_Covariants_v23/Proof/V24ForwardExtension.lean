import Proof.V24ForwardStalk

/-! # Equivariant obstruction vanishing from (5) to covariants on an entire layer -/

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

section
variable (hr : 2 ≤ r)
    (u : source n m r .transform ⟶ target n m r .covariants)
    (hs : ∀ σ, fromOp r (transformS n σ) ≫ u = u ≫ toOp r (covS n σ))
    (hq : ∀ q, fromOp r (transformQ q) ≫ u = u ≫ toOp r (covQ q))

include hr hs hq in
theorem stage_forward : u = 0 := by
  apply points
  intro w
  by_cases h : Page.Layer.Distinct w
  · exact at_edge w u hs hq hr h
  · exact (source_zero w hr h).eq_of_src _ _

end

variable (hr : 2 ≤ r) (v : partialObject n m r .transform ⟶ partialObject n m r .covariants)
    (hs : ∀ σ : Orderings m, before r (transformS n σ) ≫ v = v ≫ before r (covS n σ))
    (hq : ∀ q : R n m, before r (transformQ q) ≫ v = v ≫ before r (covQ q))

include hr hs hq

theorem obstruction_zero : obstruction hr v = 0 :=
  stage_forward hr (obstruction hr v)
    (fun σ => action hr v _ _ (hs σ)) (fun q => action hr v _ _ (hq q))

theorem extension :
    ∃! u : Layers.term n m r .transform ⟶ Layers.term n m r .covariants,
      (forgetLayer n m r).map u = v :=
  (vanishing_iff hr v).mp (obstruction_zero hr v hs hq)

theorem equivariant_extension :
    ∃! u : Layers.term n m r .transform ⟶ Layers.term n m r .covariants,
      (forgetLayer n m r).map u = v ∧
      (∀ σ : Orderings m, onLayer r (transformS n σ) ≫ u = u ≫ onLayer r (covS n σ)) ∧
      (∀ q : R n m, onLayer r (transformQ q) ≫ u = u ≫ onLayer r (covQ q)) := by
  obtain ⟨u, hu, unique⟩ := extension hr v hs hq
  refine ⟨u, ⟨hu, ?_, ?_⟩, fun f hf => unique f hf.1⟩
  · intro σ
    apply lift_intertwines hr
    rw [hu]
    exact hs σ
  · intro q
    apply lift_intertwines hr
    rw [hu]
    exact hq q

end IsoComm.V23.Forward
