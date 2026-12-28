import Proof.V19Lemma43
import Proof.V19DepthOperators
import Proof.V19CxGeo
import Proof.V19Move

/-!
# The special case of the dual Procesi factor

The finite dual basis on the unordered charts gives both projectivity
and the splitting of the polynomial evaluation maps used here.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Hilb Cx Hyper CategoryTheory.Limits
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
  (P : Ideal (R n m)) [P.IsPrime]

theorem twist_lower (J : Finset (Fin n)) :
    LowerBound (s.stalkIdeal P) s.rank (image (stalk P (twist m J).complex)) := by
  apply lower_of_depth
  intro Y hY j _
  refine le_trans (Nat.cast_le.mpr (Nat.sub_le s.rank j)) ?_
  apply depth_pi P Y (fun E : Cell (count n m) (j+1) => ↥((twist m J).part E.val))
  intro D
  have hD : D.val.Nonempty := Finset.card_pos.mp (D.property.symm ▸ Nat.succ_pos _)
  rw [Cech.Cover.part_eq _ hD]
  have := flat_operators D.val hD J
  exact s.flat_test P Y hY (operators D.val J)

theorem twist_localH (J : Finset (Fin n)) (a : ℤ) (ha : a < s.rank) :
    IsZero (localH (s.stalkIdeal P) a (image (stalk P (twist m J).complex))) :=
  (s.twist_lower P J).vanish a ha

end IsoComm.V19.Stratum

