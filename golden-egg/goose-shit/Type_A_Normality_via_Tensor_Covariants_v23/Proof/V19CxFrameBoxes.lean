import Proof.V19CxFrameDelta
import Proof.V19CxFrameRepresent

/-!
# Matching monomial charts after adding or forgetting marked points
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


lemma delta_iff (n : ℕ) (b : Box m) : delta n b ≠ 0 ↔ Function.Injective b := by
  refine ⟨fun h i j e => ?_,delta_ne n⟩
  by_contra hne
  apply h
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp [evalMatrix,e]

def matchBasic (n r m : ℕ) : Basic n m ≃ Basic r m where
  toFun b := ⟨b.val,delta_ne r ((delta_iff n b.val).mp b.property)⟩
  invFun b := ⟨b.val,delta_ne n ((delta_iff r b.val).mp b.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def matchChart (n r m : ℕ) : Fin (count n m) ≃ Fin (count r m) :=
  ((index n m).trans (matchBasic n r m)).trans (index r m).symm

def bare (S : Finset (Fin (count n m))) : Finset (Fin (count 0 m)) :=
  S.map (matchChart n 0 m).toEmbedding

def erasePoints (a : ↥S) : ↥(bare S) :=
  ⟨matchChart n 0 m a.val,Finset.mem_map_of_mem _ a.property⟩

lemma erase_box (a : ↥S) : box (erasePoints a) = box a := by
  change (index 0 m ((index 0 m).symm (matchBasic n 0 m (index n m a.val)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma erase_surj (S : Finset (Fin (count n m))) : Function.Surjective (erasePoints (S:=S)) := by
  rintro ⟨i,hi⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact ⟨⟨j,hj⟩,rfl⟩

lemma plus_erase (a : ↥S) (D : Data m T) : D.Plus (erasePoints a) ↔ D.Plus a := by
  unfold Data.Plus
  rw [erase_box]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    rw [← erase_box i]
    exact h _
  · intro h j
    obtain ⟨i,rfl⟩ := erase_surj S j
    rw [erase_box]
    exact h _

end IsoComm.V19.Hilb.Frame

