import Proof.V24DepthInputVanishing
import Proof.V24DepthInputRestrict

/-!
# Full ordered-scheme estimates used in the lower bound

For every point over a stratum the product sheaf has projective
dimension bounded by the actual number of incidences among its
chosen factors. The right-derived sheaves of sections supported on
the inverse image of the closed diagonal vanish there in degrees
strictly below the rank of the stratum.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 128000

variable {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev outside := pr₂ n m ⁻¹ᵁ Support.apart (R:=CommRingCat.of (R n m)) s.diagonal

lemma projection_chart (hS : S.Nonempty) (p : PrimeSpectrum (U S)) :
    pr₂ n m (orderedMap S hS p) = underPoint p.asIdeal := by
  rw [← Scheme.Hom.comp_apply, orderedMap_pr₂]
  rfl

omit [DecidableEq α] in
lemma outside_chart (hS : S.Nonempty) :
    orderedMap S hS ⁻¹ᵁ outside s =
      Support.apart (R:=CommRingCat.of (U S)) (pullDiagonal s S) := by
  ext p
  change (¬ s.diagonal ≤ (pr₂ n m (orderedMap S hS p)).asIdeal) ↔
    ¬ pullDiagonal s S ≤ p.asIdeal
  rw [projection_chart, pullDiagonal, Ideal.map_le_iff_le_comap]

variable (x : Glued.ordered n m) (hx : pr₂ n m x ∈ s.locus)
  (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType] (J : Finset (Fin n))

include hx

theorem ordered_bound :
    HasProjectiveDimensionLE ((Support.linearStalk x).obj (Bundles.orderedTensor M J))
      (J ∩ s.swap.hits).card := by
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas n m).chart_cover x
  change pr₂ n m (orderedMap S hS p) ∈ s.locus at hx
  rw [projection_chart] at hx
  exact stalk_estimate s p.asIdeal hx hS M J

theorem ordered_vanish (a : ℕ) (ha : a < s.rank) :
    IsZero ((Support.linearStalk x).obj
      (((Support.supported (outside s)).rightDerived a).obj (Bundles.orderedTensor M J))) := by
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas n m).chart_cover x
  change pr₂ n m (orderedMap S hS p) ∈ s.locus at hx
  rw [projection_chart] at hx
  refine zero_on_open (orderedMap S hS) (outside s) _ a p _ (outside_chart s hS) ?_
  have h := ModuleCat.isZero_iff_subsingleton.mp (vanish s p.asIdeal hx hS M J a ha)
  exact ModuleCat.isZero_iff_subsingleton.mpr h


end IsoComm.V23.DepthInput
