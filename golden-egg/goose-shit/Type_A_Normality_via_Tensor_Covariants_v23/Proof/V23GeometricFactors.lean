import Proof.V23GeometricIdeals

/-!
# Individual ideal factors and their tensor product

The multi-ideal sheaf has a canonical affine presentation as the tensor
of the sections of all the individual incidence ideal sheaves. It
respects the restriction of sections to any chart intersection.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued TensorProduct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent
open External Smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def factorRes (h : S ⊆ T) (i : Fin n) : baseUniversal S i →ₛₗ[inclBase h] baseUniversal T i :=
  External.restrict _ _ _ (preserves_base h i)

lemma factor_extension (hS : S.Nonempty) (h : S ⊆ T) (i : Fin n) :
    Extends (V:=ModuleCat.of (A S) (baseUniversal S i))
      (W:=ModuleCat.of (A T) (baseUniversal T i))
      (CommRingCat.ofHom (inclBase h)) (factorRes h i) := by
  apply (extends_iff _).mpr
  let := (inclBase h).toAlgebra
  have := flat_step hS h
  refine ⟨(External.pull (A T) (baseUniversal S i)).trans
    (LinearEquiv.ofEq _ _ (universal_map hS h i)),fun x => ?_⟩
  exact Subtype.ext ((pull_tmul (A T) (baseUniversal S i) 1 x).trans (one_mul _))

def incidenceDiagram (m : ℕ) (i : Fin n) : Cartesian (bAtlas n m) where
  obj j := ModuleCat.of (A j.val) (baseUniversal j.val i)
  step h := factorRes h i
  refl _ _ := rfl
  trans _ _ _ := rfl
  change := fun {j _} h => factor_extension j.property h i

abbrev factor (m : ℕ) (i : Fin n) : (Glued.base n m).Modules :=
  (incidenceDiagram m i).glue

def factorChart (hS : S.Nonempty) (i : Fin n) :
    Sec (baseMap S hS) (factor m i) ≃ₗ[A S] baseUniversal S i :=
  (incidenceDiagram m i).sections ⟨S,hS⟩

theorem factorChart_natural (hS : S.Nonempty) (h : S ⊆ T) (i : Fin n)
    (x : Sec (baseMap S hS) (factor m i)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    factorChart (hS.mono h) i
      (openStep (factor m i) (baseMap_comp h hS (hS.mono h)) x) =
      factorRes h i (factorChart hS i x) :=
  (incidenceDiagram m i).sections_natural (i:=⟨S,hS⟩) (j:=⟨T,hS.mono h⟩) h x

open PiTensorProduct

abbrev FactorTensor (hS : S.Nonempty) (J : Finset (Fin n)) :=
  ⨂[A S] j : ↥J, ↥(Sec (baseMap S hS) (factor m j.val))

def factors (hS : S.Nonempty) (J : Finset (Fin n)) :
    FactorTensor hS J ≃ₗ[A S] Sec (baseMap S hS) (ideals m J) :=
  (PiTensorProduct.congr (fun j : ↥J => factorChart hS j.val)).trans
    (idealSections hS J).symm

lemma factors_value (hS : S.Nonempty) (J : Finset (Fin n))
    (x : ∀ j : ↥J, Sec (baseMap S hS) (factor m j.val)) :
    idealSections hS J (factors hS J (⨂ₜ[A S] j, x j)) =
      PiTensorProduct.tprod (A S) (s:=fun j : ↥J => ↥(baseUniversal S j.val))
        (fun j => factorChart hS j.val (x j)) := by
  rw [factors,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,PiTensorProduct.congr_tprod]

theorem factors_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : FactorTensor hS J) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    openStep (ideals m J) (baseMap_comp h hS (hS.mono h)) (factors hS J x) =
      factors (hS.mono h) J (PiTensorProduct.map
        (fun j : ↥J => openStep (factor m j.val) (baseMap_comp h hS (hS.mono h))) x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul_tprod r x =>
    simp only [_root_.map_smul,map_smulₛₗ,PiTensorProduct.map_tprod]
    apply congrArg (_ • ·)
    apply (idealSections (hS.mono h) J).injective
    rw [idealSections_natural,factors_value,factors_value,baseTensorRes,
      restrictTensor,PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod (A T) (s:=fun j : ↥J => ↥(baseUniversal T j.val)))
      (funext fun j => (factorChart_natural hS h j.val (x j)).symm)

end IsoComm.V19.Hilb.Geometric
