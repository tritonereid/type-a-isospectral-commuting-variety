import Proof.V24DepthInputGlobal
import Proof.V24RingedLower

/-!
# Pullback of a stratum and cohomology supported on its inverse image

We construct the scheme-theoretic inverse image by a fiber product over
the open layer. The closed immersion obtained this way has the expected
complement. This identifies the supported cohomology over the inverse
image ring sheaf used for the local depth criterion.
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
open V19.Cech.Balance
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 123000

variable {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev layer := pr₂ n m ⁻¹ᵁ Parts.U n m s.rank
abbrev toLayer : (layer s).toScheme ⟶ (Parts.U n m s.rank).toScheme :=
  pr₂ n m ∣_ Parts.U n m s.rank
abbrev preimage := pullback (toLayer s) (Parts.inclusion s)
abbrev inside : preimage s ⟶ (layer s).toScheme :=
  pullback.fst (toLayer s) (Parts.inclusion s)

lemma toLayer_apply (x : (layer s).toScheme) :
    (Parts.U n m s.rank).ι (toLayer s x) = pr₂ n m ((layer s).ι x) := by
  rw [← Scheme.Hom.comp_apply, toLayer, morphismRestrict_ι, Scheme.Hom.comp_apply]

lemma preimage_complement :
    Ringed.complement (inside s) = (layer s).ι ⁻¹ᵁ outside s := by
  apply TopologicalSpace.Opens.ext
  change (Set.range (pullback.fst (toLayer s) (Parts.inclusion s)))ᶜ = _
  rw [Scheme.Pullback.range_fst, ← Set.preimage_compl, ← Parts.complement s]
  ext x
  change (Parts.U n m s.rank).ι (toLayer s x) ∈
      Support.apart (R:=CommRingCat.of (R n m)) s.diagonal ↔
    pr₂ n m ((layer s).ι x) ∈ Support.apart (R:=CommRingCat.of (R n m)) s.diagonal
  rw [toLayer_apply]

lemma preimage_locus (z : preimage s) :
    pr₂ n m ((layer s).ι (inside s z)) ∈ s.locus := by
  rw [← toLayer_apply, ← Parts.range_stratum]
  refine ⟨pullback.snd (toLayer s) (Parts.inclusion s) z,?_⟩
  apply congrArg (Parts.U n m s.rank).ι
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, inside, pullback.condition]

abbrev degreeZero {X : Scheme.{0}} (M : X.Modules) :=
  (DerivedCategory.Plus.singleFunctor X.Modules 0).obj M

lemma stalk_of_single {X : Scheme.{0}} (M : X.Modules) (V : X.Opens) (x : X) (a : ℤ)
    (h : ∀ d : ℕ, a = d → IsZero ((Support.linearStalk x).obj
      (((Support.supported V).rightDerived d).obj M))) :
    IsZero ((Support.linearStalk x).obj (Support.supportedSheaf V (degreeZero M) a)) := by
  let G := Support.supported V
  by_cases hn : 0 ≤ a
  · obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (h d rfl).of_iso ((Support.linearStalk x).mapIso (Support.onSingleCohomology G M d))
  · have : (onSingle G M).IsGE 0 :=
      TStructure.t.isGE_of_iso (injectiveComparison G (injectiveResolution M)) 0
    exact (Support.linearStalk x).map_isZero (isZero_of_isGE (onSingle G M) 0 a (by omega))


end IsoComm.V23.DepthInput
