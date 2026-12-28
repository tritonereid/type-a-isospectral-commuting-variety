import Proof.V19CxTensorModel
import Proof.V19CxModelMap

/-!
# The action on the dual tensor factor, computed on every Čech component
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


open Cx Cech Coloring

def tensorS (J : Finset (Fin n)) (τ : Orderings m) :
    (twistModel m J).cube.Hom (twistModel m J).cube :=
  (twistModel m J).map (inputS J τ)

def tensorQ (J : Finset (Fin n)) (p : R n m) :
    (twistModel m J).cube.Hom (twistModel m J).cube :=
  (twistModel m J).map (inputQ J p)

lemma tensorS_apply (hS : S.Nonempty) (J : Finset (Fin n)) (τ : Orderings m)
    (x : (twistModel m J).part S) :
    ((tensorS J τ).app S x : (twistModel m J).part S) ⟨hS⟩ =
      onDual J (dualS S τ) (x ⟨hS⟩) := by
  refine (twistModel m J).map_eval (inputS J τ) hS x _ ?_
  change opS n τ ((twistModel m J).read S x).val =
    (twistedEquiv hS J (onDual J (dualS S τ) (x ⟨hS⟩))).val
  rw [Model.read_apply _ hS]
  exact (input_S hS J τ (x ⟨hS⟩)).symm

lemma tensorQ_apply (hS : S.Nonempty) (J : Finset (Fin n)) (p : R n m)
    (x : (twistModel m J).part S) :
    ((tensorQ J p).app S x : (twistModel m J).part S) ⟨hS⟩ =
      onDual J (dualQ S p) (x ⟨hS⟩) := by
  refine (twistModel m J).map_eval (inputQ J p) hS x _ ?_
  change pre (embed n m p) ((twistModel m J).read S x).val =
    (twistedEquiv hS J (onDual J (dualQ S p) (x ⟨hS⟩))).val
  rw [Model.read_apply _ hS]
  exact (input_Q hS J p (x ⟨hS⟩)).symm

end IsoComm.V19.Hilb.External

