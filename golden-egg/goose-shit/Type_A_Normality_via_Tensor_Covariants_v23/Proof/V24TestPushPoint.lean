import Proof.V24TestPushReverse

/-!
# Equivariant Hom vanishing on individual stalks

At each point we allow an arbitrary morphism over the local ring
satisfying the input equivariance equations. It need not come from a
morphism defined on the entire stratum.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Cx
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
open V19.Hilb.Geometric V19.Hilb.Smooth
variable (z : (Parts.openPart s).toScheme)

abbrev localSource := (Ringed.atPoint (Parts.inclusion s) z).obj (source s)
abbrev localTarget := (atStalk s z).obj (Geometric.five n m)

theorem reverse_at (hr : 2 ≤ s.rank) (u : localSource s z ⟶ localTarget s z)
    (hS : ∀ σ, (Ringed.atPoint (Parts.inclusion s) z).map (sourceS s σ) ≫ u =
      u ≫ (atStalk s z).map (Geometric.perm n σ))
    (hQ : ∀ p, (Ringed.atPoint (Parts.inclusion s) z).map (sourceQ s p) ≫ u =
      u ≫ (atStalk s z).map (Geometric.poly p)) : u = 0 := by
  let P := Ringed.atPoint (Parts.inclusion s) z
  exact operator_criterion (atStalk s z) ((reynolds s ((s.rank:ℤ)-1)).map P) u hS
    (P.map_isZero (invariants_zero s hr _ le_rfl))
    (mono_stalk s z (Tests.orderedRow (Geometric.baseSix n m)) (Tests.ordered_short _)
      (Tests.Q n m) (Tests.lastIso n m))
    (fun p => ⟨P.map (sourceQ s p),(hQ p).symm⟩)


end IsoComm.V23.TestPush
