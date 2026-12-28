import Proof.V24LayerMain
import Proof.V24PageStalk
import Proof.V24ForwardTest

/-! # The closed layer and both action maps in the obstruction group -/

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

abbrev source (n m r : ℕ) (k : Layers.Kind) :=
  Closed.inDegree (inc n m r) (Layers.term n m r k) ((r : ℤ)-1)

abbrev target (n m r : ℕ) (l : Layers.Kind) :=
  (Ringed.localCohomology (inc n m r) r).obj (Layers.term n m r l)

abbrev onLayer (r : ℕ) (a : Layers.object n m k ⟶ Layers.object n m k) :=
  (Support.onOpen (U n m r)).map a

abbrev fromOp (r : ℕ) (a : Layers.object n m k ⟶ Layers.object n m k) :
    source n m r k ⟶ source n m r k :=
  Closed.fromAction (inc n m r) (onLayer r a) ((r:ℤ)-1)

abbrev toOp (r : ℕ) (a : Layers.object n m k ⟶ Layers.object n m k) :
    target n m r k ⟶ target n m r k :=
  (Ringed.localCohomology (inc n m r) r).map (onLayer r a)

abbrev before (r : ℕ) (a : Layers.object n m k ⟶ Layers.object n m k) :=
  (forgetLayer n m r).map (onLayer r a)

theorem action (hr : 2 ≤ r) (v : partialObject n m r k ⟶ partialObject n m r l)
    (a : Layers.object n m k ⟶ Layers.object n m k)
    (b : Layers.object n m l ⟶ Layers.object n m l)
    (he : before r a ≫ v = v ≫ before r b) :
    fromOp r a ≫ obstruction hr v = obstruction hr v ≫ toOp r b :=
  Closed.obstruction_commutes _ (Layers.upper n m hr k) (Layers.lower n m hr l)
    v (onLayer r a) (onLayer r b) he

open scoped IsoComm.V23.Page

section
variable {X Y : Scheme.{0}} (i : X ⟶ Y)
  {M N : Ringed.Modules i} (f : M ⟶ N)

/-- It suffices to check vanishing at every point of the closed subspace. -/
theorem points (h : ∀ x : X, (Ringed.atPoint i x).map f = 0) : f = 0 := by
  have hz : IsZero (Limits.image f) := by
    rw [Ringed.atPoint_zero_iff]
    intro x
    let F := Ringed.atPoint i x
    have : F.PreservesHomology := Page.atPoint_exact i x
    have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
    have : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
    have : Epi (F.map (factorThruImage f)) := F.map_epi _
    have : Mono (F.map (image.ι f)) := F.map_mono _
    apply IsZero.of_epi_eq_zero (F.map (factorThruImage f))
    rw [← cancel_mono (F.map (image.ι f)),← F.map_comp,image.fac,h,zero_comp]
  rw [← image.fac f,hz.eq_of_tgt (factorThruImage f) 0,zero_comp]

end
end IsoComm.V23.Forward
