import Proof.V24DepthInputIncidence

/-!
# The inverse image of the stratum in each local ring

At a point over the stratum, the diagonal equations cut out precisely
its inverse image in the local spectrum. Every prime of this support
therefore has the same incidence pattern.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}

variable {α : Type} (s : Stratum n m α) (Q : Ideal (U S)) [Q.IsPrime]

abbrev pullDiagonal (s : Stratum n m α) (S : Finset (Fin (count n m))) :=
  s.diagonal.map (algebraMap (R n m) (U S))

abbrev supportIdeal (s : Stratum n m α) (Q : Ideal (U S)) [Q.IsPrime] :=
  atPoint Q (pullDiagonal s S)

lemma pull_le (hq : underPoint Q ∈ s.locus) : pullDiagonal s S ≤ Q := by
  apply Ideal.map_le_iff_le_comap.mpr
  change s.diagonal ≤ (underPoint Q).asIdeal
  rw [← show (PrimeStratum (underPoint Q).asIdeal).diagonal = s.diagonal from hq]
  exact Stratum.prime_diagonal_le _

lemma support_proper (hq : underPoint Q ∈ s.locus) : supportIdeal s Q ≠ ⊤ :=
  proper_at Q (pull_le s Q hq)

lemma under_local (J : Ideal (Localization.AtPrime Q)) [J.IsPrime] : J.under (U S) ≤ Q := by
  have hu : (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).under (U S) = Q :=
    Localization.AtPrime.under_maximalIdeal
  exact (Ideal.comap_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top' (I:=J)))).trans hu.le

theorem support_iff (hq : underPoint Q ∈ s.locus)
    (J : Ideal (Localization.AtPrime Q)) [J.IsPrime] :
    supportIdeal s Q ≤ J ↔ underPoint (J.under (U S)) ∈ s.locus := by
  rw [supportIdeal, atPoint, Ideal.map_le_iff_le_comap]
  refine ⟨fun h => ?_, pull_le s _⟩
  let p := underPoint (J.under (U S))
  have hle : p.asIdeal ≤ (underPoint Q).asIdeal := Ideal.comap_mono (under_local Q J)
  have hd : s.diagonal ≤ p.asIdeal := Ideal.map_le_iff_le_comap.mp h
  change (PrimeStratum p.asIdeal).diagonal = s.diagonal
  refine le_antisymm ?_ ((s.diagonal_le_iff _).mp hd)
  rw [← show (PrimeStratum (underPoint Q).asIdeal).diagonal = s.diagonal from hq]
  exact ((PrimeStratum p.asIdeal).diagonal_le_iff _).mp
    ((Stratum.prime_diagonal_le _).trans hle)

end IsoComm.V23.DepthInput
