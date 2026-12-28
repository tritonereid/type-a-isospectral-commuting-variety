import Proof.V24BundleTensor
import Proof.V24CubePresentation
import Proof.V23AtlasOrdered

/-! # Direct image of the pulled-back tensor of a vector bundle and the ideal factors -/

noncomputable section
namespace IsoComm.V23.Bundles
open AlgebraicGeometry CategoryTheory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Affine.Descent
open V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth V19.Cx V19.Cech V19.Cech.Direct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 780000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

def nerveComparison (E : Bundle n m) (J : Finset (Fin n)) :
    Nerve.derivedSections (Nerve.diagram (E.cube J)) ≅ E.transform J :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Nerve.sectionEquiv (E.cube J) i).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      dsimp only [Bundle.transform,CochainComplex.of]
      rw [CochainComplex.of_d]
      exact (Nerve.section_d (E.cube J) i f).symm)

variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType] (J : Finset (Fin n))

def chart (hS : S.Nonempty) :
    BundlePart (bundle M) J S ≃ₗ[R n m]
      chartSections (orderedMap S hS) ((overOrdered n m).base S) (orderedTensor M J) where
  toFun := read M J hS
  invFun := (read M J hS).symm
  left_inv := (read M J hS).left_inv
  right_inv := (read M J hS).right_inv
  map_add' := map_add (read M J hS)
  map_smul' r x := by
    have e : r • x = (algebraMap (R n m) (U S) r) • x :=
      (IsScalarTower.algebraMap_smul (U S) r x).symm
    exact (congrArg (read M J hS) e).trans ((read M J hS).map_smul _ _)

def presentation :
    Atlas.CubePresentation (overOrdered n m) (orderedTensor M J) ((bundle M).cube J) where
  iso S hS := (bundleLinear (bundle M) J hS).symm.trans (chart M J hS)
  natural := by
    intro S T h hS hT x
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    obtain ⟨w,rfl⟩ := (bundleLinear (bundle M) J hS).surjective x
    simp only [LinearEquiv.trans_apply]
    have e : (bundle M).step J h (bundleLinear (bundle M) J hS w) =
        bundleLinear (bundle M) J hT (bundleRes (bundle M) J h w) :=
      (External.bundle_natural (bundle M) J hS h w).symm
    erw [e, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (openStep_apply _ (orderedMap_comp h hS hT) (read M J hS w)).symm.trans
      (natural M J h hS hT w)

/-- The full derived pushforward in the bounded below category. -/
abbrev pushPlus :=
  (Scheme.Modules.pushforward (pr₂ n m)).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (orderedTensor M J))

def pushIso :
    Affine.associated (R := CommRingCat.of (R n m)) ((bundle M).transform J) ≅
      (pushPlus M J).obj :=
  (presentation M J).compute _ (nerveComparison (bundle M) J).symm

end IsoComm.V23.Bundles
