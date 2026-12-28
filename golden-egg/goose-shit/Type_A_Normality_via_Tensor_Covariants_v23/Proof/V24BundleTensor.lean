import Proof.V19DepthMod48
import Proof.V23GeometricModels

/-! # The tensor product of an arbitrary vector bundle with the universal ideals

Use the sections of the given bundle on the actual affine intersections.
Scalar extension computes restriction, so these modules may be tensored
with the incidence ideal diagrams and pulled back to the ordered scheme.
-/

noncomputable section
namespace IsoComm.V23.Bundles
open AlgebraicGeometry CategoryTheory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Affine.Descent
open V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth V19.Cx
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 780000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}
variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType] (J : Finset (Fin n))

def diagram : Cartesian (bAtlas n m) where
  obj i := (bundle M).obj i.val
  step := fun {i j} h => (bundle M).res h
  refl _ x := (bundle M).refl x
  trans h l x := (bundle M).trans h l x
  change := by
    intro i j h
    exact (extends_iff _).mpr ⟨bundleBaseChange M h i.property, bundleBaseChange_one M h i.property⟩

abbrev exterior := (diagram M).tensor (idealDiagram m J)

abbrev orderedTensor := orderedSheaf (exterior M J)

def read (hS : S.Nonempty) : BundlePart (bundle M) J S ≃ₗ[U S]
    Sec (orderedMap S hS) (orderedTensor M J) :=
  readOrdered (exterior M J) hS

theorem natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : BundlePart (bundle M) J S) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    openStep (orderedTensor M J) (orderedMap_comp h hS hT) (read M J hS x) =
      read M J hT (bundleRes (bundle M) J h x) :=
  readOrdered_natural (exterior M J) h hS hT x

end IsoComm.V23.Bundles
