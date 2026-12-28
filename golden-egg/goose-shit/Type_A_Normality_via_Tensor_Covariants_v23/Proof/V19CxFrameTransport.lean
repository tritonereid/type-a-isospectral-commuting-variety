import Proof.V19CxFrameCompat
import Proof.V19CxTwistRes

/-!
# Natural tensor comparison before and after a vector bundle twist
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct External
variable {W : Finset (Fin (count n m))}

def align (a : ↥S) (J : Finset (Fin n)) :
    U S ⊗[A S] PulledTensor a J ≃ₗ[A S] Plain S J :=
  TensorProduct.congr (LinearEquiv.refl (A S) (U S)) (actualTensor a J)

theorem align_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (J : Finset (Fin n))
    (x : U S ⊗[A S] PulledTensor a J) :
    align b J (TensorProduct.map (orderedRes h) (actualRes a b h J) x) =
      plainRes h J (align a J x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [map_tmul,align,align,congr_tmul,congr_tmul,LinearEquiv.refl_apply,
      LinearEquiv.refl_apply,actual_natural]
    exact (TensorProduct.map_tmul (orderedRes h) (baseTensorRes h J) x (actualTensor a J y)).symm

theorem actualProduct_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (J : Finset (Fin n))
    (x : U S ⊗[A S] PulledTensor a J) :
    actualProduct b J (TensorProduct.map (orderedRes h) (actualRes a b h J) x) =
      inclIdeal h J (actualProduct a J x) := by
  change pullTensor (S:=W) ⟨_,b.property⟩ J (align b J _) = _
  rw [align_natural]
  exact pullTensor_natural ⟨_,a.property⟩ h J (align a J x)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (A S) M] [Module (A W) N]

def adjust (a : ↥S) (J : Finset (Fin n)) (M : Type) [AddCommGroup M] [Module (A S) M] :
    U S ⊗[A S] (M ⊗[A S] PulledTensor a J) ≃ₗ[A S] U S ⊗[A S] (M ⊗[A S] BaseTensor S J) :=
  TensorProduct.congr (LinearEquiv.refl (A S) (U S))
    (TensorProduct.congr (LinearEquiv.refl (A S) M) (actualTensor a J))

theorem adjust_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (J : Finset (Fin n))
    (f : M →ₛₗ[inclBase h] N) (x : U S ⊗[A S] (M ⊗[A S] PulledTensor a J)) :
    adjust b J N (TensorProduct.map (orderedRes h)
      (TensorProduct.map f (actualRes a b h J)) x) =
      TensorProduct.map (orderedRes h) (TensorProduct.map f (baseTensorRes h J))
        (adjust a J M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add,map_add,ha,hb]
    | tmul u v =>
      simp only [adjust,congr_tmul,map_tmul,LinearEquiv.refl_apply,actual_natural]

end IsoComm.V19.Hilb.Frame

