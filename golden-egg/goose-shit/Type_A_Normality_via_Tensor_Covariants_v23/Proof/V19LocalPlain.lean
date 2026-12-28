import Proof.V19TensorDepth
import Proof.V19DepthProduct
import Proof.V19LocalCov
import Proof.V19McKay

/-! 
# From flatness of the sections to the support bound

The argument works at every prime of the ambient affine space, even for
a diagonal missing that prime. There is no restriction on its rank.
-/
noncomputable section
namespace IsoComm.V19.Stratum
open Hilb Cx Hyper CategoryTheory.Limits
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
  (P : Ideal (R n m)) [P.IsPrime]
  (N : ModuleCat.{0} (Localization.AtPrime P))
  (hN : s.stalkIdeal P ≤ (Module.annihilator (Localization.AtPrime P) N).radical)

include hN in
theorem flat_test (M : Type) [AddCommGroup M] [Module (B n m) M] [Module (R n m) M]
    [IsScalarTower (B n m) (R n m) M] [Module.Flat (B n m) M] :
    (s.rank : ℕ∞) ≤ N.depth (loc P M) := by
  have hr := s.regular_of_byFlat M
  have hm : ∀ p ∈ s.equations.map (byMap n m),
      algebraMap (R n m) (Localization.AtPrime P) p ∈
      (Module.annihilator (Localization.AtPrime P) N).radical := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hN (Ideal.mem_map_of_mem _ (s.equations_mem hq))
  simpa only [List.length_map,equations_length] using regular_stalk P N M _ hm hr

theorem plain_lower (J : Finset (Fin n)) :
    LowerBound (s.stalkIdeal P) s.rank (image (stalk P (plain m J).complex)) := by
  apply lower_of_depth
  intro Y hY j _
  refine le_trans (Nat.cast_le.mpr (Nat.sub_le s.rank j)) ?_
  apply depth_pi P Y (fun E : Cell (count n m) (j+1) => ↥((plain m J).part E.val))
  intro D
  have hD : D.val.Nonempty := Finset.card_pos.mp (D.property.symm ▸ Nat.succ_pos _)
  rw [Cech.Cover.part_eq _ hD]
  have := flat_sections D.val hD J
  exact s.flat_test P Y hY (sections D.val J)

theorem plain_localH (J : Finset (Fin n)) (a : ℤ) (ha : a < s.rank) :
    IsZero (localH (s.stalkIdeal P) a (image (stalk P (plain m J).complex))) :=
  (s.plain_lower P J).vanish a ha

end IsoComm.V19.Stratum

