import Proof.V23GeometricMap
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products of quasi-coherent sheaves on the intersection atlas

Construct the tensor product by affine descent. This gives its affine
tensor presentation on every nonempty intersection, including pullback
compatibility. Maps on the first factor act on sections by tensoring with
the identity of the second factor.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules Glued TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

lemma tensor_change {R S : CommRingCat.{0}} {L M : ModuleCat R} {N P : ModuleCat S}
    {f : R ⟶ S} {u : L →ₛₗ[f.hom] N} {v : M →ₛₗ[f.hom] P}
    (hu : Extends f u) (hv : Extends f v) :
    Extends (V:=ModuleCat.of R (L ⊗[R] M)) (W:=ModuleCat.of S (N ⊗[S] P))
      f (TensorProduct.map u v) := by
  let := f.hom.toAlgebra
  obtain ⟨a,ha⟩ := (extends_iff u).mp hu
  obtain ⟨b,hb⟩ := (extends_iff v).mp hv
  apply (extends_iff _).mpr
  refine ⟨(AlgebraTensorModule.distribBaseChange R S L M).trans (TensorProduct.congr a b),?_⟩
  intro x
  change L ⊗[R] M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [tmul_add,map_add,hx,hy,map_add]
  | tmul x y =>
    rw [LinearEquiv.trans_apply,AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.congr_tmul,ha,hb,TensorProduct.map_tmul]

namespace Cartesian
variable {d : ℕ} {C : Atlas d} (D E : Cartesian C) {i j k : Patch d}

def tensor : Cartesian C where
  obj i := ModuleCat.of (C.B i.val) (D.obj i ⊗[C.B i.val] E.obj i)
  step := fun {i j} h => TensorProduct.map (D.step h) (E.step h)
  refl := by
    intro i x
    change D.obj i ⊗[C.B i.val] E.obj i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul x y => rw [map_tmul,D.refl,E.refl]
  trans := by
    intro i j k h l x
    change D.obj i ⊗[C.B i.val] E.obj i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul x y => rw [map_tmul,map_tmul,map_tmul,D.trans,E.trans]
  change := fun h => tensor_change (D.change h) (E.change h)

abbrev tensorSheaf : C.scheme.Modules := (D.tensor E).glue

def tensorSections (i : Patch d) :
    Sec (chart C i) (D.tensorSheaf E) ≃ₗ[C.B i.val]
      Sec (chart C i) D.glue ⊗[C.B i.val] Sec (chart C i) E.glue :=
  ((D.tensor E).sections i).trans
    (TensorProduct.congr (D.sections i).symm (E.sections i).symm)

variable {D} {F : Cartesian C}
def Morphism.tensorRight (f : Morphism D F) : Morphism (D.tensor E) (F.tensor E) where
  app i := (f.app i).rTensor (E.obj i)
  natural := by
    intro i j h x
    change D.obj i ⊗[C.B i.val] E.obj i at x
    change (f.app j).rTensor (E.obj j) (TensorProduct.map (D.step h) (E.step h) x) =
      TensorProduct.map (F.step h) (E.step h) ((f.app i).rTensor (E.obj i) x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul x y => rw [map_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,map_tmul,f.natural]

end Cartesian
end IsoComm.V19.Hilb.Affine.Descent
