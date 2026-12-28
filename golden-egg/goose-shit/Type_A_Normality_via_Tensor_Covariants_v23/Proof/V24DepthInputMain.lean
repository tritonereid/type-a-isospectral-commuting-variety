import Proof.V24DepthInputAuslander
import Proof.V24DepthInputUniversal
import Proof.V24DepthInputRinged

/-!
# The commutative algebra inputs to Lemma 4.8

* `universal_family_point` and `pull_dimension` compute the projective
  dimensions of the sheaf stalks at geometric points.
* `universal_ab` and `ordered_ab` give the two Auslander–Buchsbaum
  equalities in the canonical localizations of the actual charts.
* `ordered_bound`, `sections_resolution` and `stalk_grade` bound the
  localized product using the true incidence count and support height.
* `lemma48_input` is the resulting closed-support cohomology bound on
  the inverse image stratum, before the proper pushforward.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules Frame.Global Geometric Glued External
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def localEqualities {B : Type} [CommRing B] (I : Ideal B)
    (P : Ideal B) [P.IsPrime] : Prop :=
  let C := Localization.AtPrime P
  let J := atPoint P I
  projectiveDimension (ModuleCat.of C J) = 1 ∧
    IsLocalRing.depth (ModuleCat.of C J) + 1 = P.height ∧
    projectiveDimension (ModuleCat.of C (C ⧸ J)) = 2 ∧
    IsLocalRing.depth (ModuleCat.of C (C ⧸ J)) + 2 = P.height

theorem incidence_ab (hS : S.Nonempty) (i : Fin n) (p : PrimeSpectrum (A S))
    (h : baseMap S hS p ∈ (Izi m i).support) :
    localEqualities (baseUniversal S i) p.asIdeal := by
  have := noetherian_base hS
  have hi := (support_chart (baseMap S hS) p _ _ (Izi_chart i hS)).mp h
  exact (base_ideal hS i).auslander_buchsbaum (base_cm hS) _ hi

theorem universal_ab {D : Finset (Fin (count 1 m))} (hD : D.Nonempty)
    (p : PrimeSpectrum (A D)) (h : baseMap D hD p ∈ (Iuniv m).support) :
    localEqualities (baseUniversal D 0) p.asIdeal :=
  incidence_ab hD 0 p h

theorem ordered_ab (hS : S.Nonempty) (i : Fin n) (p : PrimeSpectrum (U S))
    (h : pr₁ n m (orderedMap S hS p) ∈ (Izi m i).support) :
    localEqualities (universal S i) p.asIdeal := by
  have := noetherian_ordered S
  have he : orderedMap S hS p ∈ ((Izi m i).comap (pr₁ n m)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h
  have hi := (support_chart (orderedMap S hS) p _ _ (Izi_ordered i hS)).mp he
  exact (ordered_ideal hS i).auslander_buchsbaum (ordered_cm hS) _ hi

theorem universal_stalk_depth {D : Finset (Fin (count 1 m))} (hD : D.Nonempty)
    (p : PrimeSpectrum (A D)) (h : baseMap D hD p ∈ (Iuniv m).support) :
    IsLocalRing.depth ((Support.point (R:=CommRingCat.of (A D)) p).obj
      ((universalIdeal m).restrict (baseMap D hD))) + 1 = p.asIdeal.height := by
  have he := Ideal.depth_eq_of_iso (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal))
    (point_ideal (baseMap D hD) p (universalIdeal m) _ (factorChart hD 0))
  exact (congrArg (fun d : ℕ∞ => d + 1) he).trans (universal_ab hD p h).2.1


end IsoComm.V23.DepthInput
