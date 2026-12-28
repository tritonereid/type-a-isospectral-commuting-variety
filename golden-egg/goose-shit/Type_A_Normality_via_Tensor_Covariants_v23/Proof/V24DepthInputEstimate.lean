import Proof.V24DepthInputHeight
import Proof.V24DepthInputGrade
import Proof.V24DepthInputBundle

/-!
# Depth of the tensor of the pulled-back universal ideals

The support ideal has height at least 2r-e. The localized product has a
finite free resolution costing at most r-e degrees; this also holds after
tensoring with the pulled-back bundle. We keep the stronger estimate
using only the incidences in the chosen subset.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules

lemma depth_arithmetic {c k : ℕ} {x : ℕ∞} (h : (↑c : ℕ∞) ≤ x + k) :
    (↑(c-k) : ℕ∞) ≤ x := by
  rw [ENat.natCast_sub]
  exact tsub_le_iff_right.mpr h

theorem local_estimate {R : Type} [CommRing R] [IsNoetherianRing R]
    (Q : Ideal R) [Q.IsPrime] (h : CohenMacaulay R) (I : Ideal (Localization.AtPrime Q))
    (N : ModuleCat.{0} (Localization.AtPrime Q)) (c k : ℕ) (hi : I ≠ ⊤)
    (hd : (c : ℕ∞) ≤ I.height) (hp : HasProjectiveDimensionLE N k) :
    (↑(c - k) : ℕ∞) ≤ I.depth N := by
  have hc : CohenMacaulay (Localization.AtPrime Q) :=
    CohenMacaulay.of_localization (R:=R) (S:=Localization.AtPrime Q) Q.primeCompl h
  exact depth_arithmetic (CohenMacaulay.ideal_bound I N hc hi hd hp)

variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (Q : Ideal (U S)) [Q.IsPrime] (hq : underPoint Q ∈ s.locus)

def cost (s : Stratum n m α) (J : Finset (Fin n)) := (J ∩ s.swap.hits).card

lemma cost_le (J : Finset (Fin n)) :
    cost s J ≤ s.rank - s.pfiber := by
  have h := s.inequality7
  have hc : cost s J ≤ s.swap.hits.card := Finset.card_le_card Finset.inter_subset_right
  omega

include hq

theorem product_estimate (hS : S.Nonempty) (J : Finset (Fin n))
    (N : ModuleCat.{0} (Localization.AtPrime Q)) (hp : HasProjectiveDimensionLE N (cost s J)) :
    (↑(2*s.rank - s.pfiber - cost s J) : ℕ∞) ≤ (supportIdeal s Q).depth N := by
  have := noetherian_ordered S
  exact local_estimate Q (ordered_cm hS) (supportIdeal s Q) N (2*s.rank - s.pfiber) (cost s J)
    (support_proper s Q hq) (support_height s Q hq hS) hp

theorem product_depth (hS : S.Nonempty) (J : Finset (Fin n))
    (N : ModuleCat.{0} (Localization.AtPrime Q)) (hp : HasProjectiveDimensionLE N (cost s J)) :
    (s.rank : ℕ∞) ≤ (supportIdeal s Q).depth N := by
  refine le_trans (Nat.cast_le.mpr ?_) (product_estimate s Q hq hS J N hp)
  have := cost_le s J
  have := s.inequality7
  omega

theorem ideal_depth (hS : S.Nonempty) (J : Finset (Fin n)) :
    (s.rank : ℕ∞) ≤ (supportIdeal s Q).depth
      (ModuleCat.of (Localization.AtPrime Q) (atPoint Q (idealProduct S J))) :=
  product_depth s Q hq hS J _ (ordered_product_bound Q s hq hS J)

theorem sections_depth (hS : S.Nonempty) (M : (Glued.base n m).Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (J : Finset (Fin n)) :
    (s.rank : ℕ∞) ≤ (supportIdeal s Q).depth (localized Q (sections M J hS)) :=
  product_depth s Q hq hS J _ (sections_bound J s Q hq M hS)

end IsoComm.V23.DepthInput
