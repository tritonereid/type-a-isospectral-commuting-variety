import Proof.V19CxUniversal

/-!
# Exterior products on the two chart rings
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open PiTensorProduct

theorem ordered_independent (hS : S.Nonempty) : Independent (universal S) :=
  fun _ _ hi => ordered_binary (⟨hS.choose,hS.choose_spec⟩ : ↥S) hi

theorem base_independent (hS : S.Nonempty) : Independent (baseUniversal S) := by
  have := faithful hS
  intro i J hi
  apply descend (U S) (baseUniversal S i) (baseProduct S J)
  rw [pull_universal hS,pull_product hS]
  exact ordered_binary (⟨hS.choose,hS.choose_spec⟩ : ↥S) hi

abbrev OrderedTensor (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :=
  ⨂[U S] j : ↥J, ↥(universal S j.val)

abbrev BaseTensor (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :=
  ⨂[base n m S] j : ↥J, ↥(baseUniversal S j.val)

def orderedTensor (hS : S.Nonempty) (J : Finset (Fin n)) :
    OrderedTensor S J ≃ₗ[U S] idealProduct S J :=
  tensorFamily (ordered_independent hS) J

def baseTensor (hS : S.Nonempty) (J : Finset (Fin n)) :
    BaseTensor S J ≃ₗ[base n m S] baseProduct S J :=
  tensorFamily (base_independent hS) J

lemma orderedTensor_tprod (hS : S.Nonempty) (J : Finset (Fin n))
    (x : (j : ↥J) → universal S j.val) :
    (orderedTensor hS J (⨂ₜ[U S] j, x j)).val = ∏ j, (x j).val :=
  tensorFamily_tprod (ordered_independent hS) J x

lemma baseTensor_tprod (hS : S.Nonempty) (J : Finset (Fin n))
    (x : (j : ↥J) → baseUniversal S j.val) :
    (baseTensor hS J (⨂ₜ[base n m S] j, x j)).val = ∏ j, (x j).val :=
  tensorFamily_tprod (base_independent hS) J x

def pullProduct (hS : S.Nonempty) (J : Finset (Fin n)) :
    (U S ⊗[base n m S] baseProduct S J) ≃ₗ[U S] idealProduct S J := by
  have := Procesi.flat hS
  exact (pull (U S) (baseProduct S J)).trans (LinearEquiv.ofEq _ _ (pull_product hS J))

lemma pullProduct_tmul (hS : S.Nonempty) (J : Finset (Fin n))
    (x : U S) (y : baseProduct S J) :
    (pullProduct hS J (x ⊗ₜ[base n m S] y)).val = x * includeBase S y.val := by
  have := Procesi.flat hS
  exact pull_tmul (U S) _ x y

def pullTensor (hS : S.Nonempty) (J : Finset (Fin n)) :
    (U S ⊗[base n m S] BaseTensor S J) ≃ₗ[U S] idealProduct S J :=
  ((baseTensor hS J).baseChange (base n m S) (U S) _ _).trans (pullProduct hS J)

lemma pullTensor_tmul (hS : S.Nonempty) (J : Finset (Fin n))
    (x : U S) (y : BaseTensor S J) :
    (pullTensor hS J (x ⊗ₜ[base n m S] y)).val = x * includeBase S (baseTensor hS J y).val :=
  pullProduct_tmul hS J x (baseTensor hS J y)

lemma pullTensor_tprod (hS : S.Nonempty) (J : Finset (Fin n))
    (x : U S) (y : (j : ↥J) → baseUniversal S j.val) :
    (pullTensor hS J (x ⊗ₜ[base n m S] (⨂ₜ[base n m S] j, y j))).val =
      x * ∏ j, includeBase S (y j).val := by
  rw [pullTensor_tmul,baseTensor_tprod,map_prod]

end IsoComm.V19.Hilb.External

