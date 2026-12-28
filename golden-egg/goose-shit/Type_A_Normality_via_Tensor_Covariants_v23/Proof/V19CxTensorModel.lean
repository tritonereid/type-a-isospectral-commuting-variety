import Proof.V19CxModelIso
import Proof.V19CxLinearTwist
import Proof.V19CxTwistRes
import Proof.V19CxTensorAction

/-!
# Čech realizations of the tensor products in (5) and (6)
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


open Cx Cech CategoryTheory Coloring

lemma plain_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) (x : Plain S J) :
    (plainTensor (hS.mono h) J (plainRes h J x)).val = (plainTensor hS J x).val := by
  change (pullTensor (hS.mono h) J (plainRes h J x)).val.val = _
  rw [pullTensor_natural]
  rfl

lemma twist_natural (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) (x : Twisted S J) :
    (twistTensor (hS.mono h) J (twistRes hS h J x)).val = (twistTensor hS J x).val :=
  twisted_natural hS h J x

def plainStep (_hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) :
    Plain S J →ₗ[R n m] Plain T J where
  toFun := plainRes h J
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      simp only [plainRes,smul_tmul',map_tmul,RingHom.id_apply]
      rfl

def twistStep (hS : S.Nonempty) (h : S ⊆ T) (J : Finset (Fin n)) :
    Twisted S J →ₗ[R n m] Twisted T J where
  toFun := twistRes hS h J
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      simp only [twistRes,smul_tmul',map_tmul,RingHom.id_apply]
      rfl

def plainModel (m : ℕ) (J : Finset (Fin n)) : Model (plain m J) where
  obj S := ModuleCat.of (R n m) (Plain S J)
  iso hS := plainTensor hS J
  res hS h := plainStep hS h J
  natural hS h := plain_natural hS h J

def twistModel (m : ℕ) (J : Finset (Fin n)) : Model (twist m J) where
  obj S := ModuleCat.of (R n m) (Twisted S J)
  iso hS := twistTensor hS J
  res hS h := twistStep hS h J
  natural hS h := twist_natural hS h J

/-- The genuine exterior tensors in (5), including the dual, on all
nonempty intersections of the cover. -/
def formula5 (n m : ℕ) :
    (twistModel m (Finset.univ : Finset (Fin n))).complex ≅
      (twist m (Finset.univ : Finset (Fin n))).complex :=
  (twistModel m _).chainIso

/-- Formula (6), in either orientation by varying n and m. -/
def formula6 (n m : ℕ) :
    (plainModel m (Finset.univ : Finset (Fin n))).complex ≅
      (plain m (Finset.univ : Finset (Fin n))).complex :=
  (plainModel m _).chainIso

end IsoComm.V19.Hilb.External

