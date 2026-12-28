import Proof.V19CxTensor
import Proof.V19CxPiRestrict
import Proof.V19Bundle

/-!
# Restriction on ordered and unordered exterior products
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


def incU (h : S ⊆ T) : U S →+* U T :=
  (Subalgebra.inclusion (ordered_mono h)).toRingHom

def orderedRes (h : S ⊆ T) : U S →ₛₗ[inclBase h] U T where
  toFun := incU h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma preserves_ordered (h : S ⊆ T) (i : Fin n) (x : U S) (hx : x ∈ universal S i) :
    incU h x ∈ universal T i := fun k => hx k

lemma preserves_base (h : S ⊆ T) (i : Fin n) (x : base n m S)
    (hx : x ∈ baseUniversal S i) : inclBase h x ∈ baseUniversal T i := fun k => hx k

def orderedTensorRes (h : S ⊆ T) (J : Finset (Fin n)) :
    OrderedTensor S J →ₛₗ[incU h] OrderedTensor T J :=
  restrictTensor (incU h) (preserves_ordered h) J

def baseTensorRes (h : S ⊆ T) (J : Finset (Fin n)) :
    BaseTensor S J →ₛₗ[inclBase h] BaseTensor T J :=
  restrictTensor (inclBase h) (preserves_base h) J

lemma orderedTensor_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : OrderedTensor S J) :
    (orderedTensor (hS.mono h) J (orderedTensorRes h J x)).val =
      incU h (orderedTensor hS J x).val :=
  tensor_natural (ordered_independent hS) (ordered_independent (hS.mono h))
    (incU h) (preserves_ordered h) J x

lemma baseTensor_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : BaseTensor S J) :
    (baseTensor (hS.mono h) J (baseTensorRes h J x)).val =
      inclBase h (baseTensor hS J x).val :=
  tensor_natural (base_independent hS) (base_independent (hS.mono h))
    (inclBase h) (preserves_base h) J x

abbrev Plain (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :=
  U S ⊗[base n m S] BaseTensor S J

def plainRes (h : S ⊆ T) (J : Finset (Fin n)) :
    Plain S J →ₛₗ[inclBase h] Plain T J :=
  TensorProduct.map (orderedRes h) (baseTensorRes h J)

theorem pullTensor_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n))
    (x : Plain S J) :
    pullTensor (hS.mono h) J (plainRes h J x) =
      inclIdeal h J (pullTensor hS J x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    apply Subtype.ext
    rw [plainRes,TensorProduct.map_tmul,pullTensor_tmul,baseTensor_natural]
    change _ = incU h (pullTensor hS J (x ⊗ₜ[base n m S] y)).val
    rw [pullTensor_tmul,map_mul]
    rfl

end IsoComm.V19.Hilb.External

