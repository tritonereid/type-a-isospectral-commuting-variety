import Proof.V24RingedPoint
import Proof.V24TestPushSequence

/-!
# Monicity at every stratum stalk

The target ring is the ordinary local ring of the open layer at the
image point. We retain the scalar action on the stalk and verify
additivity and preservation of monomorphisms by forgetting to
abelian groups.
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

section
open TopCat
variable {X Y : Scheme.{0}} (p : X ⟶ Y) (x : X)

instance point_additive : (Ringed.atPoint p x).Additive where
  map_add := by
    intro M N u v
    let H := SheafOfModules.toSheaf.{0} (Ringed.ring p)
    have : (Closed.atPoint (Ringed.ring p) x).Additive :=
      inferInstanceAs ((H ⋙ Sheaf.forget Closed.Ab X.toTopCat) ⋙
        Presheaf.stalkFunctor _ x).Additive
    ext z
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a z)
      ((Closed.atPoint (Ringed.ring p) x).map_add (f:=u) (g:=v))

instance point_mono : (Ringed.atPoint p x).PreservesMonomorphisms where
  preserves {M N} u hu := by
    apply (ModuleCat.mono_iff_injective _).mpr
    let H := SheafOfModules.toSheaf.{0} (Ringed.ring p)
    have := H.map_mono u
    have e := (Upper.stalk (X:=X.toTopCat) x).map_mono (H.map u)
    exact (AddCommGrpCat.mono_iff_injective _).mp e
end

variable (z : (Parts.openPart s).toScheme)

abbrev atStalk := F s ⋙ Ringed.atPoint (Parts.inclusion s) z

variable (S : ShortComplex (Glued.ordered n m).Modules)
    (hS : S.ShortExact) (M : (Glued.base n m).Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (e : S.X₃ ≅ Bundles.orderedTensor M Finset.univ)

include hS e

theorem mono_stalk : Mono ((atStalk s z).map S.f) := by
  have := mono s S hS M e
  exact (Ringed.atPoint (Parts.inclusion s) z).map_mono ((F s).map S.f)

theorem injective_stalk : Function.Injective ((atStalk s z).map S.f) :=
  (ModuleCat.mono_iff_injective _).mp (mono_stalk s z S hS M e)

end IsoComm.V23.TestPush
