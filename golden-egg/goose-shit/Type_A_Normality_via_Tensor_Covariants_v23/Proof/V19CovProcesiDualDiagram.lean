import Proof.V19CovProcesiBundle
import Proof.V19DepthGlueCartesian
import Proof.V19CxFrameProcesi

/-!
# Gluing the dual of the Procesi sheaf by its dual restriction maps
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



open Hilb.External Hilb.Smooth Cx Coloring


open TensorProduct Hilb.Frame Hilb.Affine.Descent
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def orderedExtension (hS : S.Nonempty) (h : S ⊆ T) :
    letI := (inclBase h).toAlgebra
    A T ⊗[A S] U S ≃ₗ[A T] U T := by
  letI := (inclBase h).toAlgebra
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  exact (LinearEquiv.baseChange (A S) (A T) _ _ (chart S hS).symm).trans
    ((openTensor (P n m) (baseMap_comp h hS (hS.mono h))).trans (chart T (hS.mono h)))

lemma orderedExtension_one (hS : S.Nonempty) (h : S ⊆ T) (x : U S) :
    letI := (inclBase h).toAlgebra
    orderedExtension hS h (1 ⊗ₜ[A S] x) = orderedRes h x := by
  let := (inclBase h).toAlgebra
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  dsimp only [orderedExtension,LinearEquiv.trans_apply]
  rw [LinearEquiv.baseChange_tmul,openTensor_one,chart_natural h hS (hS.mono h),
    LinearEquiv.apply_symm_apply]
  rfl

lemma dualExtension (hS : S.Nonempty) (h : S ⊆ T) :
    Extends (V:=ModuleCat.of (A S) (Dual S)) (W:=ModuleCat.of (A T) (Dual T))
      (CommRingCat.ofHom (inclBase h)) (dualRes hS h) := by
  apply (extends_iff _).mpr
  let := (inclBase h).toAlgebra
  have := finite hS
  have := projective hS
  refine ⟨dualChange (orderedExtension hS h),fun x => ?_⟩
  apply dual_ext (hS.mono h)
  intro p
  let y := onChart S p
  change dualChange (orderedExtension hS h) ((1 : A T) ⊗ₜ[A S] x) (orderedRes h y) =
    dualRes hS h x (orderedRes h y)
  rw [dualRes_apply,← orderedExtension_one hS h,dualChange_apply,one_mul]
  rfl

def dualDiagram (n m : ℕ) : Cartesian (bAtlas n m) where
  obj i := ModuleCat.of (A i.val) (Dual i.val)
  step := fun {i j} h => dualRes i.property h
  refl i x := by
    apply dual_ext i.property
    intro p
    exact dualRes_apply i.property (le_refl i.val) x (onChart i.val p)
  trans := fun {i j k} h l x => dualRes_trans i.property h l x
  change := fun {i j} h => dualExtension i.property h

end IsoComm.V19.Hilb.Procesi
