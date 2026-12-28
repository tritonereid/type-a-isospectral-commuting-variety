import Proof.V24PageLayer
import Proof.V24FixedGeometric
import Proof.V24ForwardTest

/-! # Cohomology of (5) on strata of the closed layer -/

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

open Sheaves
section
variable (p : PrimeSpectrum (R n m)) (a : ℕ)

/-- Positive cohomology of (5) at the critical degree forces all z
coordinates to be distinct. The argument uses the fiber calculation
and the vanishing off the incidence locus. -/
theorem absent (ha : 0 < a) (he : (PrimeStratum p.asIdeal).rank = a+1)
    (h : ¬ Function.Injective (PrimeStratum p.asIdeal).z) :
    Subsingleton ↥((Upper.atPoint p a).obj (push5 n m)) := by
  have ht : Subsingleton (StalkH (T n m) p a) :=
    Module.notMem_support_iff.mp (fun hp => h (Edge.twist_injective a ha p hp he))
  have ht' : Subsingleton (StalkH (model5 n m).complex p a) :=
    ((model5 n m).stalkIso p a).toEquiv.subsingleton_congr.mpr ht
  refine ((Upper.atPoint p a).mapIso (identify5 n m)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp ?_
  exact (Affine.onStalk (R:=ring n m) p a (model5 n m).complex).toEquiv.subsingleton_congr.mpr ht'

/-- This proof only transports the fixed part along the comparison
with the geometric Čech model of (5). -/
theorem fixed_at (hr : 2 ≤ (PrimeStratum p.asIdeal).rank)
    (ha : (PrimeStratum p.asIdeal).rank - 1 ≤ a) :
    Subsingleton (Upper.Fixed (fun σ : Orderings m =>
      (Upper.atPoint p a).map (geometricS n σ))) := by
  refine Upper.fixed_iso ((Upper.atPoint p a).mapIso (identify5 n m))
    (u:=fun σ : Orderings m => (Upper.atPoint p a).map (tensorSMap n σ))
    (fun σ => ?_) ((Sheaves.lemma47 p hr).2.1 a ha)
  have h := congrArg (Upper.atPoint p a).map (identify5_S n σ)
  simp only [Functor.map_comp] at h
  exact h
end

abbrev restr (n m r : ℕ) :=
  Ringed.restrictedH (U n m r).ι (inc n m r) ((r:ℤ)-1)

theorem no_fixed (n m : ℕ) (hr : 2 ≤ r) :
    IsZero (Ringed.fixed (fun σ : Orderings m =>
      (restr n m r).map (geometricS n σ))) := by
  apply (Ringed.fixed_zero_iff (U n m r).ι (inc n m r) _
    (geometricS n (m:=m))).mpr
  rw [show (r:ℤ)-1 = ((r-1 : ℕ) : ℤ) by omega]
  apply Upper.restrictedH_fixed
  intro w
  have hw := Page.Layer.rank w (by omega)
  exact fixed_at (Page.Layer.p w) _ (by rw [hw]; exact hr) (by rw [hw])

theorem restricted_trace (n m : ℕ) (hr : 2 ≤ r) :
    (∑ σ : Orderings m, (restr n m r).map (geometricS n σ)) = 0 :=
  trace_zero ((push6Fixed n m).action.map (restr n m r)) (no_fixed n m hr)

end IsoComm.V23.Forward
