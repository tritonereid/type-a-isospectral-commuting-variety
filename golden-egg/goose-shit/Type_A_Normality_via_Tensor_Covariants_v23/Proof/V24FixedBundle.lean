import Proof.V24FixedLocal
import Proof.V24FixedDescend
import Proof.V23GeometricModels

/-!
# Geometric evaluation and normalized trace

The invariant isomorphism exists before taking any direct image. We
construct its two maps on the Hilbert scheme with spectator coordinates
for an arbitrary extra tensor factor, then pull the splitting back to
the ordered scheme.
-/

noncomputable section
namespace IsoComm.V23.Fixed
open AlgebraicGeometry CategoryTheory
open V19 V19.Cx V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Geometric
open V19.Hilb.Affine.Descent V19.Hilb.Affine.Descent.Cartesian
open scoped Classical
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ} (D : Cartesian (bAtlas n m))

/-- Tensor by the normalized trace on the dual Procesi bundle. -/
def insertTrace : Morphism D ((Procesi.dualDiagram n m).tensor D) where
  app i := Trace.insertion i.val (D.obj i)
  natural := fun {i j} h x =>
    Trace.insertion_natural i.property (show i.val ⊆ j.val from h) (D.step h) x

/-- Contract the dual bundle factor against the constant function one. -/
def evaluateOne : Morphism ((Procesi.dualDiagram n m).tensor D) D where
  app i := Trace.contraction i.val (D.obj i)
  natural := fun {i j} h x =>
    Trace.contraction_natural i.property (show i.val ⊆ j.val from h) (D.step h) x

/-- The fixed part after tensoring the dual bundle with any descended sheaf. -/
def tensorBundle : Reynolds
    (fun σ : Orderings m => ((dualPermutation n σ).tensorRight D).descend) D.glue :=
  descendReynolds _ (insertTrace D) (evaluateOne D)
    (fun i => Trace.scale i.val) (fun _ => rfl)
    (fun i => Trace.scale_card i.val)
    (fun i x => Trace.tensor_one i.val (D.obj i) x)
    (fun i σ τ x => Trace.tensor_mul i.val (D.obj i) σ τ x)
    (fun i x => Trace.contraction_insertion i.val (D.obj i) x)
    (fun i x => Trace.insertion_contraction i.val (D.obj i) x)

/-- Application to the actual input sheaves of the two direct images. -/
def beforePush (n m : ℕ) :
    Reynolds (Geometric.perm (m := m) n) (Geometric.six n m) :=
  (tensorBundle (baseSix n m)).map (Scheme.Modules.pullback (pr₁ n m))

theorem beforePush_incl (n m : ℕ) :
    (beforePush n m).incl = onOrdered (insertTrace (baseSix n m)) := rfl

theorem beforePush_proj (n m : ℕ) :
    (beforePush n m).proj = onOrdered (evaluateOne (baseSix n m)) := rfl

end IsoComm.V23.Fixed
