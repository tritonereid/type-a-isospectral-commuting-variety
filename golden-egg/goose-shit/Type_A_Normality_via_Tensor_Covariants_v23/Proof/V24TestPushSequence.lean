import Proof.V24TestPushTriangle
import Proof.V24DepthPushMain

/-!
# The quotient step of Proposition 5.1

First take the actual derived direct image along the proper projection.
Restrict to the open layer, then derive closed support over the inverse
image structure sheaf as in Definition 4.4. The vanishing for the
quotient makes the first map injective in degree equal to the rank.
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

/-- Direct image followed by the derived support functor on the stratum. -/
abbrev total : DerivedCategory.Plus (Glued.ordered n m).Modules ⥤
    DerivedCategory (Ringed.Modules (Parts.inclusion s)) :=
  (pushforward (pr₂ n m)).rightDerivedFunctorPlus ⋙ DepthPush.target s ⋙ DerivedCategory.Plus.ι

/-- Cohomology on the stratum in any degree, as a covariant additive functor. -/
abbrev cohomology (a : ℤ) :
    (Glued.ordered n m).Modules ⥤ Ringed.Modules (Parts.inclusion s) :=
  degree (total s) a

/-- The functor used in the final paragraph of Proposition 5.1. -/
abbrev F := cohomology s s.rank

instance additive : (F s).Additive := by
  unfold F cohomology degree
  infer_instance

variable (S : ShortComplex (Glued.ordered n m).Modules)
    (hS : S.ShortExact) (M : (Glued.base n m).Modules)
    [M.IsLocallyFree] [M.IsFiniteType]

theorem previous {J : Finset (Fin n)} (e : S.X₃ ≅ Bundles.orderedTensor M J) :
    IsZero ((cohomology s ((s.rank : ℤ)-1)).obj S.X₃) :=
  (DepthPush.lower_after_push s M J _ (sub_one_lt _)).of_iso ((cohomology s _).mapIso e)

include hS

theorem mono_subset {J : Finset (Fin n)} (e : S.X₃ ≅ Bundles.orderedTensor M J) :
    Mono ((F s).map S.f) :=
  mono_step hS (total s) s.rank (previous s S M e)

theorem mono (e : S.X₃ ≅ Bundles.orderedTensor M Finset.univ) :
    Mono ((F s).map S.f) := by
  have hz := DepthPush.lemma48_via_base_change s M ((s.rank : ℤ)-1) (sub_one_lt _)
  exact mono_step hS (total s) s.rank (hz.of_iso ((cohomology s _).mapIso e))

end IsoComm.V23.TestPush
