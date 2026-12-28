import Proof.V24TestsTensor
import Proof.V24BundleRealize

/-! # The third object of the evaluation sequence is the bundle input of Lemma 4.8 -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Procesi
variable {n m : ℕ} {S T W : Finset (Fin (count n m))}

open Cartesian Geometric

instance finite_Q (n m : ℕ) : (Q n m).IsFiniteType := (bundle n m).1
instance free_Q (n m : ℕ) : (Q n m).IsLocallyFree := (bundle n m).2

variable (D : Cartesian (bAtlas n m)) [D.glue.IsFiniteType] [D.glue.IsLocallyFree]

def identify (i : Patch (count n m)) : (Bundles.diagram D.glue).obj i ≃ₗ[A i.val] D.obj i :=
  (bundleChart D.glue i.property).trans (D.sections i)

def toDiagram : Morphism (Bundles.diagram D.glue) D where
  app i := (identify D i).toLinearMap
  natural := by
    intro i j h x
    let f := inclBase (show i.val ⊆ j.val from h)
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) :=
      Diagram.openInclusion (bAtlas n m) h i.property
    change D.sections j (bundleChart D.glue j.property ((Hilb.Affine.bundle D.glue).res h x)) = _
    rw [Hilb.Affine.bundle_natural D.glue h i.property j.property]
    exact D.sections_natural h (bundleChart D.glue i.property x)

def tensorIso (E : Cartesian (bAtlas n m)) :
    ((Bundles.diagram D.glue).tensor E).glue ≅ (D.tensor E).glue := by
  let a := (toDiagram D).tensorRight E
  have eq (i : Patch (count n m)) : Function.Bijective (a.app i) :=
    ((identify D i).rTensor (E.obj i)).bijective
  have := injective_on_charts a (fun i => (eq i).injective)
  have := surjective_on_charts a (fun i => (eq i).surjective)
  have := isIso_of_mono_of_epi a.descend
  exact asIso a.descend

def lastIso (n m : ℕ) :
    (orderedRow (baseSix n m)).X₃ ≅ Bundles.orderedTensor (Q n m) Finset.univ :=
  (Scheme.Modules.pullback (pr₁ n m)).mapIso
    (tensorIso (residual n m) (baseSix n m)).symm

end IsoComm.V23.Tests
