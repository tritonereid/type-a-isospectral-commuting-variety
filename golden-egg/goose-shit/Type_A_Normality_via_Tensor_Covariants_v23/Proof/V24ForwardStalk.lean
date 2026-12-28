import Proof.V24ForwardSource
import Proof.V24PageEmbed
import Proof.V24ForwardLinear

/-! # Detecting a morphism by its critical edge at each point -/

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

open Page.Layer hiding target
set_option maxRecDepth 5600
open scoped IsoComm.V23.Page IsoComm.V23.Sheaves

abbrev read (w : closed n m r) :=
  Page.Supports.read (R:=Sheaves.ring n m) (base n m r) (inc n m r) w

variable (w : closed n m r)

theorem read_trace (hr : 2 ≤ r) :
    (∑ σ : Orderings m, (read w).map (fromOp r (transformS n σ))) = 0 := by
  rw [← Functor.map_sum,source_trace n m hr,Functor.map_zero]

variable (u : source n m r .transform ⟶ target n m r .covariants)
  (hS : ∀ σ, fromOp r (transformS n σ) ≫ u = u ≫ toOp r (covS n σ))
  (hQ : ∀ q, fromOp r (transformQ q) ≫ u = u ≫ toOp r (covQ q))

include hS hQ in
theorem at_edge (hr : 2 ≤ r) (hz : Distinct w) :
    (Ringed.atPoint (inc n m r) w).map u = 0 := by
  have hr' : 0 < r := by omega
  have hσ (σ : Orderings m) : (read w).map (fromOp r (transformS n σ)) ≫ (read w).map u =
      (read w).map u ≫ Page.Layer.inputS w σ := by
    have h := congrArg (read w).map (hS σ)
    simp only [Functor.map_comp] at h
    exact h
  have hq (q : R n m) : (read w).map (fromOp r (transformQ q)) ≫ (read w).map u =
      (read w).map u ≫ Page.Layer.inputQ w q := by
    have h := congrArg (read w).map (hQ q)
    simp only [Functor.map_comp] at h
    exact h
  have hu := zero_after (p:=p w) (d:=r) (B:=Source w)
    (ρ:=fun σ => (read w).map (fromOp r (transformS n σ)))
    (β:=fun q => (read w).map (fromOp r (transformQ q)))
    (π:=Page.Layer.inputS w) (γ:=Page.Layer.inputQ w)
    (Page.Layer.rank w hr') ((read w).map u) (embed w hr' hz) (embed_injective w hr' hz)
    (embed_s w hr' hz) (embed_q w hr' hz) hσ hq (read_trace w hr)
  let F := Page.localScalars (R:=Sheaves.ring n m) (base n m r) (inc n m r w)
  apply F.map_injective
  rw [F.map_zero]
  exact hu

end IsoComm.V23.Forward
