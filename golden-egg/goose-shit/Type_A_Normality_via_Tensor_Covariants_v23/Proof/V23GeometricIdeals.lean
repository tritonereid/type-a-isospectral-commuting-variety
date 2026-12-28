import Proof.V23GeometricTensor
import Proof.V19DepthOpenPB
import Proof.V19CxTensorRes
import Mathlib.RingTheory.Flat.Localization

/-!
# The universal factors in (5) and (6)

By localization of the incidence conditions, their defining ideals
extend along each chart inclusion. Multiplication is an isomorphism on
the exterior tensor, so extension of the product ideal along the flat
inclusion also computes extension of the tensor, with its given transition
on every pure tensor.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued TensorProduct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent External Smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S T V : Finset (Fin (count n m))}

lemma universal_map (hS : S.Nonempty) (h : S ⊆ T) (i : Fin n) :
    (baseUniversal S i).map (inclBase h) = baseUniversal T i := by
  let := (inclBase h).toAlgebra
  let a : ↥S := ⟨_,hS.choose_spec⟩
  let z : A S := ∏ j ∈ T, (bAtlas n m).weight S a j
  have : IsLocalization.Away z (A T) := (bAtlas n m).loc h a
  have e : (baseUniversal T i).under (A S) = baseUniversal S i := by
    exact Ideal.ext fun _ => Iff.rfl
  rw [← e]
  exact IsLocalization.map_under (Submonoid.powers z) (A T) (baseUniversal T i)

lemma product_map (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) :
    (baseProduct S J).map (inclBase h) = baseProduct T J := by
  let φ := Ideal.mapHom (inclBase h)
  change φ (∏ i ∈ J, baseUniversal S i) = ∏ i ∈ J, baseUniversal T i
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => universal_map hS h i

lemma flat_step (hS : S.Nonempty) (h : S ⊆ T) :
    letI := (inclBase h).toAlgebra
    Module.Flat (A S) (A T) := by
  let := (inclBase h).toAlgebra
  let a : ↥S := ⟨_,hS.choose_spec⟩
  let z : A S := ∏ j ∈ T, (bAtlas n m).weight S a j
  have : IsLocalization.Away z (A T) := (bAtlas n m).loc h a
  exact IsLocalization.flat (A T) (Submonoid.powers z)

lemma tensor_extension (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) :
    Extends (V:=ModuleCat.of (A S) (BaseTensor S J)) (W:=ModuleCat.of (A T) (BaseTensor T J))
      (CommRingCat.ofHom (inclBase h)) (baseTensorRes h J) := by
  apply (extends_iff _).mpr
  let := (inclBase h).toAlgebra
  have := flat_step hS h
  let e : (A T ⊗[A S] baseProduct S J) ≃ₗ[A T] baseProduct T J :=
    (External.pull (A T) (baseProduct S J)).trans (LinearEquiv.ofEq _ _ (product_map hS h J))
  refine ⟨(LinearEquiv.baseChange (A S) (A T) _ _ (baseTensor hS J)).trans
    (e.trans (baseTensor (hS.mono h) J).symm),?_⟩
  intro x
  apply (baseTensor (hS.mono h) J).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.baseChange_tmul]
  apply Subtype.ext
  rw [baseTensor_natural hS]
  exact (pull_tmul (A T) (baseProduct S J) 1 (baseTensor hS J x)).trans (one_mul _)

def idealDiagram (m : ℕ) (J : Finset (Fin n)) : Cartesian (bAtlas n m) where
  obj i := ModuleCat.of (A i.val) (BaseTensor i.val J)
  step := fun {i j} h => baseTensorRes h J
  refl i x := by
    apply (baseTensor i.property J).injective
    exact Subtype.ext (baseTensor_natural i.property (le_refl i.val) J x)
  trans := by
    intro i j k h l x
    apply (baseTensor k.property J).injective
    apply Subtype.ext
    change (baseTensor k.property J (baseTensorRes l J (baseTensorRes h J x))).val =
      (baseTensor k.property J (baseTensorRes (h.trans l) J x)).val
    rw [baseTensor_natural j.property,baseTensor_natural i.property,
      baseTensor_natural i.property]
    rfl
  change := fun {i j} h => tensor_extension i.property h J

/-- The sheaf on the Hilbert scheme with spectators, assembled from the
indicated exterior product of the actual universal incidence ideals. -/
abbrev ideals (m : ℕ) (J : Finset (Fin n)) : (Glued.base n m).Modules :=
  (idealDiagram m J).glue

def idealSections (hS : S.Nonempty) (J : Finset (Fin n)) :
    Sec (baseMap S hS) (ideals m J) ≃ₗ[A S] BaseTensor S J :=
  (idealDiagram m J).sections ⟨S,hS⟩

theorem idealSections_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : Sec (baseMap S hS) (ideals m J)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    idealSections (hS.mono h) J
      (openStep (ideals m J) (baseMap_comp h hS (hS.mono h)) x) =
      baseTensorRes h J (idealSections hS J x) :=
  (idealDiagram m J).sections_natural (i:=⟨S,hS⟩) (j:=⟨T,hS.mono h⟩) h x

end IsoComm.V19.Hilb.Geometric
