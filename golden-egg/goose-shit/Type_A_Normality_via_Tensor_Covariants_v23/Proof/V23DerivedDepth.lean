import Proof.V23TorsionColim
import Proof.V23Germ411

/-! # Remark 4.6 with the actual right derived torsion functor -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
variable {R : Type} [CommRing R] (J : Ideal R) {M N : ModuleCat.{0} R}


theorem derived_iff (d : ℕ) :
    IsZero (localH J d (Q.obj (single 0 M))) ↔ IsZero (((torsion J).rightDerived d).obj M) := by
  rw [ModuleCat.isZero_iff_subsingleton,ModuleCat.isZero_iff_subsingleton]
  exact (derivedTorsion J M d).toEquiv.subsingleton_congr

theorem criterion_derived [IsLocalRing R] [IsNoetherianRing R] (hJ : J ≠ ⊤)
    (M : ModuleCat.{0} R) [Module.Finite R M] (c : ℤ) :
    (c.toNat : ℕ∞) ≤ J.depth M ↔
      ∀ d : ℕ, (d : ℤ) < c → IsZero (((torsion J).rightDerived d).obj M) := by
  refine ⟨fun h d hd => (derived_iff J d).mp
    ((criterion J hJ M _).mp h d (by omega)), fun h => ?_⟩
  apply (criterion J hJ M _).mpr
  intro a ha
  by_cases ht : a < 0
  · exact (lower J hJ M (d := 0) (by simp)).vanish a (by simpa)
  · rw [← Int.toNat_of_nonneg (le_of_not_gt ht)]
    exact (derived_iff J _).mpr (h _ (by omega))

open V19.Cx V19.Hilb V19.Stratum
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

omit [DecidableEq α] in
theorem remark46 (F : Type) [AddCommGroup F] [Module (Hilb.R n m) F]
    [Module.Finite (Hilb.R n m) F] (c : ℤ) :
    (c.toNat : ℕ∞) ≤ stratumDepth s F ↔
    ∀ d : ℕ, (d : ℤ) < c → ∀ x : s.locus,
      IsZero (((torsion (s.stalkIdeal x.val.asIdeal)).rightDerived d).obj (loc x.val.asIdeal F)) := by
  rw [stratumDepth_eq,depthOn,le_iInf_iff]
  have hi (x : s.locus) : s.stalkIdeal x.val.asIdeal ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (s.stalkIdeal_le_maximal _ ((show (PrimeStratum x.val.asIdeal).diagonal =
        s.diagonal from x.property).symm.le.trans (prime_diagonal_le _)))
  exact ⟨fun h d hd x => (criterion_derived _ (hi x) _ c).mp (h x) d hd,
    fun h x => (criterion_derived _ (hi x) _ c).mpr (fun d hd => h d hd x)⟩

end IsoComm.V23.Support
