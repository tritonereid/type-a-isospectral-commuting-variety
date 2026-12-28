import Proof.V24StratumRange

/-! # The prime in the ambient affine scheme of a point of the diagonal stratum -/

noncomputable section
namespace IsoComm.V23.Upper
open V19 V19.Cx V19.Stratum Parts
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 44000
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev openMap := (U n m s.rank).ι.base

abbrev stratumMap := (inclusion s).base

abbrev stratumPrime (z : (openPart s).toScheme) : Ambient n m :=
  (U n m s.rank).ι (inclusion s z)

lemma stratum_mem (z : (openPart s).toScheme) : stratumPrime s z ∈ s.locus := by
  rw [← range_stratum s]
  exact ⟨z,rfl⟩

lemma rank_stratum (z : (openPart s).toScheme) :
    (PrimeStratum (stratumPrime s z).asIdeal).rank = s.rank := by
  have h : (PrimeStratum (stratumPrime s z).asIdeal).diagonal = s.diagonal := stratum_mem s z
  exact le_antisymm ((PrimeStratum (stratumPrime s z).asIdeal).rank_mono h.le)
    (s.rank_mono h.ge)

end IsoComm.V23.Upper
