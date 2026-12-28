import Proof.V19CxFramePull
import Proof.V19CxTensorRes

/-!
# Exterior tensor of the actual pullbacks of the unmarked universal ideal
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open PiTensorProduct TensorProduct External

abbrev PulledTensor (a : ↥S) (J : Finset (Fin n)) :=
  ⨂[A S] j : ↥J, PulledIdeal a j.val

def actualTensor (a : ↥S) (J : Finset (Fin n)) : PulledTensor a J ≃ₗ[A S] BaseTensor S J :=
  PiTensorProduct.congr fun j => pullIdeal a j.val

lemma actualTensor_tprod (a : ↥S) (J : Finset (Fin n)) (x : (j : ↥J) → PulledIdeal a j.val) :
    actualTensor a J (⨂ₜ[A S] j, x j) =
      PiTensorProduct.tprod (A S) (s := fun j : ↥J => ↥(baseUniversal S j.val))
        (fun j => pullIdeal a j.val (x j)) :=
  PiTensorProduct.congr_tprod (s := fun j : ↥J => PulledIdeal a j.val)
    (t := fun j : ↥J => ↥(baseUniversal S j.val)) (fun j : ↥J => pullIdeal a j.val) x

def actualProduct (a : ↥S) (J : Finset (Fin n)) :
    (U S ⊗[A S] PulledTensor a J) ≃ₗ[U S] idealProduct S J :=
  ((actualTensor a J).baseChange (A S) (U S) _ _).trans (pullTensor ⟨_,a.property⟩ J)

def purePull (a : ↥S) (i : Fin n) (x : A S) (f : family (erasePoints a)) : PulledIdeal a i :=
  let := prAlg a i
  x ⊗ₜ[Unmarked S] f

theorem actualProduct_pure (a : ↥S) (J : Finset (Fin n))
    (u : U S) (x : ↥J → A S) (f : ↥J → family (erasePoints a)) :
    (actualProduct a J (u ⊗ₜ[A S] (⨂ₜ[A S] j, purePull a j.val (x j) (f j)))).val =
      u * ∏ j : ↥J, includeBase S (x j * projectPlane a j.val (f j).val) := by
  change (pullTensor (S:=S) ⟨_,a.property⟩ J
    (u ⊗ₜ[A S] actualTensor a J (⨂ₜ[A S] j, purePull a j.val (x j) (f j)))).val = _
  rw [actualTensor_tprod]
  refine (pullTensor_tprod (S:=S) ⟨_,a.property⟩ J u
    (fun j => pullIdeal a j.val (purePull a j.val (x j) (f j)))).trans ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => congrArg (includeBase S)
    (pullIdeal_tmul a j.val (x j) (f j))

end IsoComm.V19.Hilb.Frame

