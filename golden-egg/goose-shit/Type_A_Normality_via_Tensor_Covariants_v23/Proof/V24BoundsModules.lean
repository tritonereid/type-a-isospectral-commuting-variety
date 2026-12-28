import Proof.V24Bounds
import Proof.V24ClosedHom
import Proof.V24RingedUpper
import Proof.V24RingedLower

/-! # Equation (8) with values in modules on the diagonal stratum -/

noncomputable section
namespace IsoComm.V23.Comparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Compare
open Sheaves Support
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 90000
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

open Parts

abbrev layer (K : DerivedCategory.Plus (ambient n m).Modules) :=
  ((restrictFunctor (U n m s.rank).ι).rightDerivedFunctorPlus.obj K)

def openComparison (K : DerivedCategory.Plus (ambient n m).Modules) (a : ℤ) :
    (Ringed.along s a).obj K.obj ≅ Closed.inDegree (inclusion s) (layer s K) a :=
  (Ringed.pull (inclusion s)).mapIso ((homologyFunctor _ a).mapIso
    ((Integral.exactIso (restrictFunctor (U n m s.rank).ι)).app K))

lemma upper_ring (K : DerivedCategory.Plus (ambient n m).Modules)
    (h : ∀ a : ℤ, (s.rank : ℤ) ≤ a → IsZero ((Upper.along s a).obj K.obj)) :
    Closed.Upper (inclusion s) (layer s K) s.rank := by
  intro a ha
  have hz := (Ringed.restriction_zero_iff (U n m s.rank).ι (inclusion s) K.obj a).mpr (h a ha)
  exact hz.of_iso (openComparison s K a).symm

lemma lower_ring (L : DerivedCategory.Plus (ambient n m).Modules)
    (h : ∀ a : ℤ, a < s.rank → IsZero (Support.localSheaf s L a)) :
    Closed.Lower (inclusion s) (layer s L) s.rank := by
  intro a ha
  exact (Ringed.onPart_zero_iff _ _ _ (Ringed.stratum_complement s) L a).mpr (h a ha)

theorem equation8_modules (hr : 2 ≤ s.rank) :
    Closed.Upper (inclusion s) (layer s (covPlus n m)) s.rank ∧
    Closed.Upper (inclusion s) (layer s (transformPlus n m)) s.rank ∧
    Closed.Lower (inclusion s) (layer s (covPlus n m)) s.rank ∧
    Closed.Lower (inclusion s) (layer s (transformPlus n m)) s.rank :=
  ⟨upper_ring s _ (cov_upper s hr),upper_ring s _ (Upper.push_upper s hr),
    lower_ring s _ (cov_lower s),lower_ring s _ (transform_lower s)⟩

end IsoComm.V23.Comparison
