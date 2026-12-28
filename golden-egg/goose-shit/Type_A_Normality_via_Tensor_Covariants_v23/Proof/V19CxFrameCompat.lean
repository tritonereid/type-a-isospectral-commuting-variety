import Proof.V19CxFrameRestrict
import Proof.V19CxFrameTotal

/-!
# Naturality for the tensor of the literal universal family pullbacks
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open PiTensorProduct TensorProduct External
variable {W : Finset (Fin (count n m))}

lemma pullPure (a : ↥S) (i : Fin n) (x : A S) (f : family (erasePoints a)) :
    (pullIdeal a i (purePull a i x f)).val = x * projectPlane a i f.val :=
  pullIdeal_tmul a i x f

theorem restrictPulled_pure (a : ↥S) (b : ↥W) (h : S ⊆ W) (i : Fin n)
    (x : A S) (f : family (erasePoints a)) :
    restrictPulled a b h i (purePull a i x f) =
      purePull b i (inclBase h x) (familyRes a b h f) := by
  apply (pullIdeal b i).injective
  apply Subtype.ext
  rw [restrictPulled_apply,pullPure,pullPure,map_mul]
  exact congrArg (inclBase h x * ·) (DFunLike.congr_fun (project_natural a b h i) f.val)

def actualRes (a : ↥S) (b : ↥W) (h : S ⊆ W) (J : Finset (Fin n)) :
    PulledTensor a J →ₛₗ[inclBase h] PulledTensor b J :=
  PiTensorProduct.map fun j => restrictPulled a b h j.val

theorem actual_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (J : Finset (Fin n))
    (x : PulledTensor a J) :
    actualTensor b J (actualRes a b h J x) = baseTensorRes h J (actualTensor a J x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul_tprod r x =>
    rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ]
    rw [actualRes,PiTensorProduct.map_tprod,actualTensor_tprod,actualTensor_tprod,
      baseTensorRes,restrictTensor,PiTensorProduct.map_tprod]
    exact congrArg (fun u => inclBase h r • PiTensorProduct.tprod (A W)
      (s := fun j : ↥J => ↥(baseUniversal W j.val)) u)
      (funext fun j => Subtype.ext (restrictPulled_apply a b h j.val (x j)))

end IsoComm.V19.Hilb.Frame

