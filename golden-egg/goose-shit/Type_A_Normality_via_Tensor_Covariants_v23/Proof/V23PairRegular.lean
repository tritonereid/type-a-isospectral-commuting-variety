import Proof.V19CovSmoothRegular
import Proof.V19DepthDimAffine

/-! # Regular sequences from the dimension of an affine component -/
noncomputable section
namespace IsoComm.V23.Pair
open scoped Classical
open Algebra Module V19.Hilb IsLocalRing RingTheory.Sequence
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 550000
variable (k D : Type) [Field k] [CharZero k] [CommRing D] [Algebra k D]
  [IsDomain D] [FiniteType k D]

lemma generic_lower (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ ringKrullDim D)
    [Module.Finite (FractionRing D) (Derivation k D (FractionRing D))] :
    d ≤ finrank (FractionRing D) (Derivation k D (FractionRing D)) := by
  let L := FractionRing D
  obtain ⟨s,ds,z,hs,hz⟩ := Strict.parameters k D
  have hds := hd.trans hs
  rw [← WithBot.coe_natCast,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_le] at hds
  let f : Fin s → Derivation k D L := fun i => (ds i).compAlgebraMap D
  have hl : LinearIndependent L f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hh := DFunLike.congr_fun hg (z i)
    simpa [f,Derivation.compAlgebraMap_apply,LinearMap.sum_apply,hz,smul_eq_mul] using hh
  have := hl.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact hds.trans this

theorem sequence (p : Ideal D) [p.IsPrime] (d r : ℕ)
    (hd : (d : WithBot ℕ∞) ≤ ringKrullDim D)
    (hr : ringKrullDim (D ⧸ p) + r < (d : WithBot ℕ∞))
    (ht : ∀ (L : Type) [Field L] [Algebra k L] [Algebra D L],
      Module.Finite L (Derivation k D L) ∧ finrank L (Derivation k D L) ≤ d) :
    ∃ l : List (Localization.AtPrime p), l.length = r+1 ∧
      (∀ x ∈ l, x ∈ maximalIdeal (Localization.AtPrime p)) ∧
        IsWeaklyRegular (Localization.AtPrime p) l := by
  have := (ht (FractionRing D)).1
  exact Smooth.local_depth k (FractionRing D) (IsFractionRing.injective D (FractionRing D)) p d r
    hr (ht _) ⟨this, generic_lower k D d hd⟩

end IsoComm.V23.Pair
