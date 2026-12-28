import Proof.V19Bundle
import Proof.V19LocalPlain

/-!
# Lemma 4.3

The universal ideal product on each ordered intersection is flat over
all the second coordinates. Tensor its sections with the sections of E on
the base of the correspondence. On each intersection this is a summand
of a finite power of the original module. The lower bound is valid for
every diagonal and every choice of incidence factors.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Hilb Cx Hyper CategoryTheory.Limits
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
    (P : Ideal (R n m)) [P.IsPrime] (E : Bundle n m) (J : Finset (Fin n))

theorem part_test (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (N : ModuleCat.{0} (Localization.AtPrime P))
    (hN : s.stalkIdeal P ≤ (Module.annihilator (Localization.AtPrime P) N).radical) :
    (s.rank : ℕ∞) ≤ N.depth (loc P (E.part J S)) := by
  have := flat_idealProduct S hS J
  exact le_trans (s.flat_test P N hN (idealProduct S J))
    (split_tensor (A:=↥(base n m S)) (E:=↥(E.obj S)) (M:=↥(idealProduct S J)) P N)

theorem bundle_lower :
    LowerBound (s.stalkIdeal P) s.rank (image (stalk P (E.transform J))) := by
  apply lower_of_depth
  intro N hN j _
  refine le_trans (Nat.cast_le.mpr (Nat.sub_le s.rank j)) ?_
  apply depth_pi P N (fun D : Cell (count n m) (j+1) => E.part J D.val)
  intro D
  exact s.part_test P E J D.val (Finset.card_pos.mp (by rw [D.property]; omega)) N hN

theorem lemma43 (x : Ambient n m) (a : ℤ) (ha : a < s.rank) :
    IsZero (localH (s.stalkIdeal x.asIdeal) a
      (image (stalk x.asIdeal (E.transform Finset.univ)))) :=
  (s.bundle_lower x.asIdeal E Finset.univ).vanish a ha

end IsoComm.V19.Stratum

