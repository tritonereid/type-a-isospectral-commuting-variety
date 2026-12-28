import Proof.V24StratumSupport
import Proof.V23Germ411

/-! # Depth and actual sheaf vanishing on the stratum

The depth criterion is proved with all integer cohomological degrees.
Applying it to each term of the covariant complex gives the two ranges
of vanishing on the first page of (9).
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

variable (F : Type) [AddCommGroup F] [Module (R n m) F]

abbrev degreeZero :=
  (DerivedCategory.Plus.singleFunctor (Parts.space n m).Modules 0).obj
    (tilde (R:=Sheaves.ring n m) (ModuleCat.of _ F))

theorem negative (a : ℤ) (ha : a < 0) :
    IsZero (localSheaf s (degreeZero (n:=n) (m:=m) F) a) := by
  let G := supported (apart (R:=Sheaves.ring n m) s.diagonal)
  let L := tilde (R:=Sheaves.ring n m) (ModuleCat.of _ F)
  have hy : (onSingle G L).IsGE 0 :=
    TStructure.t.isGE_of_iso (injectiveComparison G (injectiveResolution L)) 0
  apply (localSheaf_iff s _ _).mpr
  intro x
  exact (point (R:=Sheaves.ring n m) x.val).map_isZero (isZero_of_isGE (onSingle G L) 0 a ha)

theorem degree_iff (d : ℕ) :
    IsZero (localSheaf s (degreeZero (n:=n) (m:=m) F) d) ↔
      ∀ x : s.locus, IsZero (sheafSupportedAt s F x d) := by
  rw [localSheaf_iff]
  apply forall_congr'
  intro x
  let e := (point (R:=Sheaves.ring n m) x.val).mapIso
    (onSingleCohomology (supported (apart (R:=Sheaves.ring n m) s.diagonal))
      (tilde (R:=Sheaves.ring n m) (ModuleCat.of _ F)) d)
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-- Depth on the stratum is detected by vanishing in all lower degrees. -/
theorem depth_iff_localSheaf [Module.Finite (R n m) F] (c : ℤ) :
    (c.toNat : ℕ∞) ≤ stratumDepth s F ↔
      ∀ a : ℤ, a < c → IsZero (localSheaf s (degreeZero (n:=n) (m:=m) F) a) := by
  rw [remark46_sheaf s F c]
  constructor
  · intro h a ha
    by_cases he : 0 ≤ a
    · obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le he
      exact (degree_iff s F d).mpr (h d ha)
    · exact negative s F a (by omega)
  · exact fun h d hd => (degree_iff s F d).mp (h d hd)

theorem page9 (d : ℕ) :
    (∀ a : ℤ, a < (s.rank : ℤ) - d →
      IsZero (localSheaf s (degreeZero (n:=n) (m:=m) (term n m d)) a)) ∧
    (Function.Injective s.z → ∀ a : ℤ, a < 2 * ((s.rank : ℤ) - d) →
      IsZero (localSheaf s (degreeZero (n:=n) (m:=m) (term n m d)) a)) := by
  have : Module.Finite (R n m) (term n m d) := finite_term n m d
  refine ⟨(depth_iff_localSheaf s _ _).mp ?_,fun h => (depth_iff_localSheaf s _ _).mp ?_⟩
  · rw [show ((s.rank : ℤ) - d).toNat = s.rank - d by omega]
    exact (lemma411_sequences s d).1
  · rw [show (2 * ((s.rank : ℤ) - d)).toNat = 2 * (s.rank - d) by omega]
    exact (lemma411_sequences s d).2 h

end IsoComm.V23.Support
