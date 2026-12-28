import Proof.V24Support48
import Proof.V24ResAt
import Proof.V24StratumRange
import Proof.V24BundleRealize

/-! # Local cohomology on the actual locally closed stratum

The complex is restricted to the open layer and the closed-support functor
is derived there. Its degree cohomology is pulled back as an abelian sheaf
to the stratum. This implements Definition 4.4, using the complement
identified by Parts.complement.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Hilb V19.Hilb.Glued V19.Cx V19.Cech.Balance
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 115000

variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev localSheaf (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :=
  onPart (Parts.U n m s.rank).ι (Parts.inclusion s)
    (apart (R:=Sheaves.ring n m) s.diagonal) Z a

theorem localSheaf_iff (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :
    IsZero (localSheaf s Z a) ↔ ∀ x : s.locus,
      IsZero (supportedH (R:=Sheaves.ring n m) x.val s.diagonal a Z) := by
  rw [localSheaf,part_zero_iff]
  constructor
  · intro h x
    obtain ⟨x,hx⟩ := x
    obtain ⟨z,rfl⟩ := (show x ∈ Set.range (fun z : (Parts.openPart s).toScheme =>
      (Parts.U n m s.rank).ι (Parts.inclusion s z)) from (Parts.range_stratum s).symm ▸ hx)
    exact ModuleCat.isZero_iff_subsingleton.mpr (h z)
  · intro h z
    have hz : (Parts.U n m s.rank).ι (Parts.inclusion s z) ∈ s.locus := by
      rw [← Parts.range_stratum]
      exact ⟨z,rfl⟩
    exact ModuleCat.isZero_iff_subsingleton.mp (h ⟨_,hz⟩)

/-- Lemma 4.8 with the locally closed support and the actual derived direct image. -/
theorem lemma48 (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (a : ℤ) (ha : a < s.rank) :
    IsZero (localSheaf s (Bundles.pushPlus M Finset.univ) a) :=
  (localSheaf_iff _ _ _).mpr (Bundles.lemma48 s M a ha)

end IsoComm.V23.Support
