import Proof.V24DepthInputPart

/-!
# Lower bound before the proper pushforward in Lemma 4.8

This is the cohomology over the inverse image of the ambient structure
sheaf on the actual preimage stratum of the ordered scheme, as in
Definition 4.4. We allow all subsets of marked factors, in addition to
the full product in Lemma 4.8.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules Glued DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 123000

variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
  (J : Finset (Fin n)) (a : ℤ) (ha : a < s.rank)

abbrev supportedProduct : Ringed.Modules (inside s) :=
  (Ringed.onPart (layer s).ι (inside s) a).obj (degreeZero (Bundles.orderedTensor M J))

include ha

theorem lower : IsZero (supportedProduct s M J a) := by
  rw [supportedProduct, Ringed.onPart_zero_iff _ _ _ (preimage_complement s),
    Support.part_zero_iff]
  intro z
  have hz := stalk_of_single (Bundles.orderedTensor M J) (outside s)
    ((layer s).ι (inside s z)) a (fun d hd =>
      ordered_vanish s _ (preimage_locus s z) M J d (by omega))
  exact ModuleCat.isZero_iff_subsingleton.mp hz

/-- The whole product appearing in the proof of Lemma 4.8. -/
theorem lemma48_input :
    IsZero ((Ringed.onPart (layer s).ι (inside s) a).obj
      (degreeZero (Bundles.orderedTensor M Finset.univ))) :=
  lower s M Finset.univ a ha


end IsoComm.V23.DepthInput
