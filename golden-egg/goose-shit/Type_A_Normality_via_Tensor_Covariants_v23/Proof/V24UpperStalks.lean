import Proof.V24UpperVanish
import Proof.V23StalkMain
import Proof.V23AtlasMain

/-! # Vanishing at primes for the geometric transform and both input actions -/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry DerivedCategory
open V19 V19.Cx V19.Hilb V19.Hilb.External V19.Hilb.Compare Sheaves
attribute [local instance] HasDerivedCategory.standard

variable {n m : ℕ} (p : PrimeSpectrum (R n m))

abbrev atPoint (a : ℕ) : DerivedCategory (ambient n m).Modules ⥤ AddCommGrpCat.{0} :=
  ambientH (ambient n m) (a : ℤ) ⋙ stalk (X:=(ambient n m).toTopCat) p

theorem push_at (hr : 2 ≤ (PrimeStratum p.asIdeal).rank)
    (a : ℕ) (ha : (PrimeStratum p.asIdeal).rank ≤ a) :
    Subsingleton ↥((atPoint p a).obj (push5 n m)) :=
  ((atPoint p a).mapIso (identify5 n m)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
    ((Sheaves.lemma47 p hr).1 a ha)

theorem covariants_fixed_at (hr : 2 ≤ (PrimeStratum p.asIdeal).rank)
    (a : ℕ) (ha : (PrimeStratum p.asIdeal).rank - 1 ≤ a) :
    Subsingleton (Fixed (fun σ : Orderings m => (atPoint p a).map (operator (permute n σ).map))) :=
  (Sheaves.lemma47 p hr).2.2 a ha

theorem push_fixed_at (hr : 2 ≤ (PrimeStratum p.asIdeal).rank)
    (a : ℕ) (ha : (PrimeStratum p.asIdeal).rank - 1 ≤ a) :
    Subsingleton (Fixed (fun σ : Orderings m => (atPoint p a).map (geometricS n σ))) := by
  refine fixed_iso ((atPoint p a).mapIso (geometricComparison n m))
    (u:=fun σ : Orderings m => (atPoint p a).map (operator (permute n σ).map))
    (fun σ => ?_) (covariants_fixed_at p hr a ha)
  have h := congrArg (atPoint p a).map (geometricComparison_S n σ)
  simp only [Functor.map_comp] at h
  exact h

end IsoComm.V23.Upper
