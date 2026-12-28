import Proof.V24TautChart
import Proof.V23GeometricModels

/-!
# Product ideals on the ordered correspondence

The pullback of the exterior tensor is read as the product ideal on
every nonempty ordered chart. Dropping factors means multiplying them
into the coefficient ring and gives ordinary inclusion of ideals.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

lemma smaller {B : Type} [CommRing B] (J : Fin m → Ideal B) (h : D ⊆ E) :
    ∏ j ∈ E, J j ≤ ∏ j ∈ D, J j := by
  rw [← Finset.prod_sdiff h]
  exact Ideal.mul_le_right

def dropFactors (hS : S.Nonempty) (h : D ⊆ E) :
    BaseTensor S E →ₗ[A S] BaseTensor S D :=
  (baseTensor hS D).symm.toLinearMap.comp
    ((Submodule.inclusion (show baseProduct S E ≤ baseProduct S D from
      smaller (baseUniversal S) h)).comp (baseTensor hS E).toLinearMap)

lemma dropFactors_value (hS : S.Nonempty) (h : D ⊆ E) (x : BaseTensor S E) :
    (baseTensor hS D (dropFactors hS h x)).val = (baseTensor hS E x).val := by
  rw [dropFactors, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

def dropDiagram (n : ℕ) (h : D ⊆ E) :
    Cartesian.Morphism (idealDiagram n E) (idealDiagram n D) where
  app i := dropFactors i.property h
  natural := by
    intro i j u x
    apply (baseTensor j.property D).injective
    apply Subtype.ext
    symm
    change (baseTensor j.property D (baseTensorRes u D (dropFactors i.property h x))).val =
      (baseTensor j.property D (dropFactors j.property h (baseTensorRes u E x))).val
    rw [baseTensor_natural i.property,dropFactors_value,dropFactors_value,
      baseTensor_natural i.property]

abbrev productSheaf (n : ℕ) (D : Finset (Fin m)) : (Glued.ordered m n).Modules :=
  orderedSheaf (idealDiagram n D)

abbrev dropMap (n : ℕ) (h : D ⊆ E) : productSheaf n E ⟶ productSheaf n D :=
  onOrdered (dropDiagram n h)

def productRead (hS : S.Nonempty) (D : Finset (Fin m)) :
    idealProduct S D ≃ₗ[U S] Hilb.Affine.Sec (orderedMap S hS) (productSheaf n D) :=
  (pullTensor hS D).symm.trans (readOrdered (idealDiagram n D) hS)

def includeIdeal (S : Finset (Fin (count m n))) (h : D ⊆ E) :
    idealProduct S E →ₗ[U S] idealProduct S D :=
  Submodule.inclusion (smaller (universal S) h)

lemma pull_drop (hS : S.Nonempty) (h : D ⊆ E) (x : Plain S E) :
    pullTensor hS D (((dropFactors hS h).lTensor (U S)) x) =
      includeIdeal S h (pullTensor hS E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul u y =>
    apply Subtype.ext
    change _ = (pullTensor hS E (u ⊗ₜ[A S] y)).val
    rw [LinearMap.lTensor_tmul,pullTensor_tmul,pullTensor_tmul,dropFactors_value]

theorem productRead_map (hS : S.Nonempty) (h : D ⊆ E) (x : idealProduct S E) :
    (dropMap n h).app (orderedMap S hS ''ᵁ ⊤) (productRead hS E x) =
      productRead hS D (includeIdeal S h x) := by
  refine (readOrdered_map (dropDiagram n h) hS ((pullTensor hS E).symm x)).trans ?_
  apply congrArg (readOrdered (idealDiagram n D) hS)
  apply (pullTensor hS D).injective
  exact (pull_drop hS h ((pullTensor hS E).symm x)).trans (by
    rw [LinearEquiv.apply_symm_apply]
    exact ((pullTensor hS D).apply_symm_apply _).symm)

end IsoComm.V23.SingleMark
