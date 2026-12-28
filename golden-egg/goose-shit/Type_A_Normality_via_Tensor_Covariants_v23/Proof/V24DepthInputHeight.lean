import Proof.V24DepthInputSupport
import Proof.V24DepthInputCohenCharts
import Proof.V24FiberBoundStratum

/-!
# The codimension bound over a diagonal stratum

We combine the tower inequality at a prime with the constant fiber
dimension and the codimension of the diagonal on the affine target.
The tangent calculation on the ordered charts converts the quotient
dimension estimate into a height bound without a catenarity hypothesis.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 175000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (Q : Ideal (U S)) [Q.IsPrime] (hq : underPoint Q ∈ s.locus)

lemma diagonal_at {P : PrimeSpectrum (R n m)} (hp : P ∈ s.locus) :
    (↑(2*s.rank) : ℕ∞) ≤ P.asIdeal.height := by
  rw [← s.codimension]
  exact Ideal.height_mono (show s.diagonal ≤ P.asIdeal from
    (show (PrimeStratum P.asIdeal).diagonal = s.diagonal from hp).ge.trans
      (Stratum.prime_diagonal_le _))

lemma arithmetic {a b c : WithBot ℕ∞} {r e : ℕ} {h : ℕ∞}
    (hf : a ≤ b + ↑e) (hk : b + h ≤ c) (hd : (↑r : ℕ∞) ≤ h) (hr : e ≤ r) :
    a + ↑(r - e) ≤ c := by
  refine le_trans (add_le_add_left hf _) (le_trans ?_ hk)
  rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le hr,← WithBot.coe_natCast]
  exact add_le_add_right (WithBot.coe_le_coe.mpr hd) _

lemma tower_bound (k : Type) {A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [Algebra.FiniteType A B] (P : Ideal A) [P.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hp : P = Q.under A) {e : ℕ}
    (hf : ringKrullDim (P.Fiber B) ≤ (e : WithBot ℕ∞)) :
    ringKrullDim (B ⧸ Q) ≤ ringKrullDim (A ⧸ P) + (e : WithBot ℕ∞) := by
  have h := Dimension.tower_cut k P Q hp 0 Q.zero_mem
  refine h.trans (add_le_add_right ?_ _)
  exact (ringKrullDim_quotient_le _).trans hf

lemma chart_tower (P : Ideal (R n m)) [P.IsPrime] (hp : P = Q.under (R n m)) :
    ringKrullDim (U S ⧸ Q) ≤ ringKrullDim (R n m ⧸ P) +
      (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  have := Fiber.chart_finite S
  have : Algebra.FiniteType ℂ (U S) :=
    .trans (inferInstance : Algebra.FiniteType ℂ (R n m)) inferInstance
  exact tower_bound (k:=ℂ) (A:=R n m) (B:=U S) P Q hp (fiber_dim_all P S)

include hq

lemma quotient_dimension :
    ringKrullDim (U S ⧸ Q) + (↑(2*s.rank - s.pfiber) : WithBot ℕ∞) ≤ ↑(2*(m+n)) := by
  let P := Q.under (R n m)
  have : P.IsPrime := Ideal.comap_isPrime Q _
  have hf := chart_tower Q P rfl
  have he : (PrimeStratum P).pfiber = s.pfiber := FiberBound.pfiber_eq s (underPoint Q) hq
  have hd : (↑(2*s.rank) : ℕ∞) ≤ P.height := diagonal_at s (P:=underPoint Q) hq
  have hr : s.pfiber ≤ 2*s.rank := by have := s.inequality7; omega
  rw [he] at hf
  exact arithmetic hf ((Dimension.height_dim P).trans_eq (Dimension.dim_planes n m)) hd hr

theorem point_height (hS : S.Nonempty) :
    (↑(2*s.rank - s.pfiber) : ℕ∞) ≤ Q.height := by
  have := noetherian_ordered S
  have hd := quotient_dimension s Q hq
  cases h : 2*s.rank - s.pfiber with
  | zero => simp
  | succ r =>
    rw [h, Nat.cast_succ, ← add_assoc] at hd
    obtain ⟨u,hu,hm,hs⟩ := strict_depth S hS Q r (Dimension.strict_of_succ hd)
    rw [← hu]
    exact le_trans (Acyclic.depth_of_regular (IsLocalRing.maximalIdeal _)
      (ModuleCat.of _ (Localization.AtPrime Q)) u hm hs) (depthAt_le Q)

theorem support_height (hS : S.Nonempty) :
    (↑(2*s.rank - s.pfiber) : ℕ∞) ≤ (supportIdeal s Q).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun J hJ => ?_
  have := hJ.1.1
  have hm := (support_iff s Q hq J).mp hJ.1.2
  rw [← IsLocalization.height_under Q.primeCompl J]
  exact point_height s _ hm hS

end IsoComm.V23.DepthInput
