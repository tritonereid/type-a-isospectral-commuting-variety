import Proof.V19CovProcesiDualDiagram
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-! # From linear base change to semilinear chart restrictions -/

noncomputable section
namespace IsoComm.V23.Pair.Point
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D E M N : Type} [CommRing D] [CommRing E]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N] [Module E N]

def semi (r : D →+* E) [Algebra D E] [IsScalarTower D E N]
    (hr : r = algebraMap D E) (f : M →ₗ[D] N) : M →ₛₗ[r] N where
  toFun := f
  map_add' := map_add f
  map_smul' a b := by rw [hr,IsScalarTower.algebraMap_smul,map_smul]

lemma extends_base (r : D →+* E)
    (tower : letI := r.toAlgebra; IsScalarTower D E N)
    (f : M →ₗ[D] N) (u : M →ₛₗ[r] N)
    (hu : ∀ x, u x = f x)
    (hf : letI := r.toAlgebra; letI := tower; IsBaseChange E f) :
    Extends (V:=ModuleCat.of D M) (W:=ModuleCat.of E N) (CommRingCat.ofHom r) u := by
  let := r.toAlgebra
  let := tower
  apply (extends_iff _).mpr
  exact ⟨hf.equiv,fun x => by rw [IsBaseChange.equiv_tmul,one_smul,hu]⟩

end IsoComm.V23.Pair.Point
