import Proof.V24BundleTensor
import Proof.V23GeometricRealize

/-! # Recovery of the original vector bundle from the tensor construction -/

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

def realization : Cartesian.Realization (diagram M) M where
  read i := (bundleChart M i.property).symm
  natural := by
    intro i j h x
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase (show i.val ⊆ j.val from h)))) :=
      Diagram.openInclusion (bAtlas n m) h i.property
    obtain ⟨w,rfl⟩ := (bundleChart M i.property).surjective x
    apply (bundleChart M j.property).injective
    change bundleChart M j.property ((bundleChart M j.property).symm _) =
      bundleChart M j.property ((bundle M).res h ((bundleChart M i.property).symm _))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,
      Hilb.Affine.bundle_natural M h i.property j.property, openStep_apply]

def recover : M ≅ (diagram M).glue := (realization M).iso

lemma recover_chart (hS : S.Nonempty) (x : Sec (baseMap S hS) M) :
    (diagram M).sections ⟨S,hS⟩ ((recover M).hom.app (baseMap S hS ''ᵁ ⊤) x) =
      (bundleChart M hS).symm x :=
  (realization M).iso_value ⟨S,hS⟩ x

end IsoComm.V23.Bundles
