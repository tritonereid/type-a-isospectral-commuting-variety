import Proof.V24FiberBoundDirect
import Proof.V24RingedUpper
import Proof.V19DepthRank

/-!
# The higher direct image bounds on each diagonal stratum

The fiber dimension is constant on the stratum. We pull the cohomology
sheaf of the open restriction back to the stratum over the actual inverse
image ring. If a mixed stratum has repeated z-labels the bound improves by
one, killing the source of the obstruction in Proposition 5.1.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open V19.Cx V19.Hilb V19.Hilb.Glued
variable {n m : ℕ}
open V19.Stratum
variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (p : PrimeSpectrum (R n m))

lemma pfiber_eq (hp : p ∈ s.locus) : (PrimeStratum p.asIdeal).pfiber = s.pfiber := by
  let u := PrimeStratum p.asIdeal
  have he (i j : Fin m) : u.p i = u.p j ↔ s.p i = s.p j :=
    (s.mem_locus p).mp hp (.inr i) (.inr j)
  have hw (a) (ha : a ∈ u.ps) : ∃ k, u.p k = a := (u.mem_ps _).mp ha
  choose w hw using hw
  have hc : u.ps.card = s.ps.card := by
    refine Finset.card_bij (fun a ha => s.p (w a ha))
      (fun a ha => (s.mem_ps _).mpr ⟨_,rfl⟩) ?_ ?_
    · intro a ha b hb hab
      exact (hw a ha).symm.trans (((he _ _).mpr hab).trans (hw b hb))
    · intro b hb
      obtain ⟨k,rfl⟩ := (s.mem_ps b).mp hb
      exact ⟨u.p k, (u.mem_ps _).mpr ⟨k,rfl⟩, (he _ _).mp (hw _ _)⟩
  exact congrArg (m - ·) hc

theorem dimension_on (hp : p ∈ s.locus) :
    topologicalKrullDim ((pr₂ n m).fiber p) = (s.pfiber : WithBot ℕ∞) := by
  rw [dimension_fiber, pfiber_eq s p hp]

variable (M : (Glued.ordered n m).Modules) [M.IsQuasicoherent]

theorem stalk_on (hp : p ∈ s.locus) (a : ℕ) (ha : s.pfiber < a) :
    IsZero (stalkH (pr₂ n m) p M a) :=
  above_partition p M a (by rw [pfiber_eq s p hp]; exact ha)

theorem along_zero (a : ℤ) (ha : (s.pfiber : ℤ) < a) :
    IsZero ((Ringed.along s a).obj (Affine.push (pr₂ n m) M)) := by
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  apply (Ringed.restriction_zero_iff (Parts.U n m s.rank).ι (Parts.inclusion s)
    (Affine.push (pr₂ n m) M) (a : ℤ)).mpr
  apply Upper.restrictedH_zero
  intro z
  exact ModuleCat.isZero_iff_subsingleton.mp
    (stalk_on s (Upper.stratumPrime s z) M (Upper.stratum_mem s z) a (by omega))

variable (hm : ∃ k i, s.p k = s.z i)
include hm

theorem mixed_zero (a : ℤ) (ha : (s.rank : ℤ) ≤ a) :
    IsZero ((Ringed.along s a).obj (Affine.push (pr₂ n m) M)) :=
  along_zero s M a (by have := s.fiber_lt hm; omega)

theorem repeated_zero (hz : ¬ Function.Injective s.z) (a : ℤ) (ha : (s.rank : ℤ) - 1 ≤ a) :
    IsZero ((Ringed.along s a).obj (Affine.push (pr₂ n m) M)) := by
  have h := (s.fiber_cases hm).resolve_right (fun e => hz e.2.2)
  exact along_zero s M a (by omega)

theorem repeated_stalk (hp : p ∈ s.locus) (hz : ¬ Function.Injective s.z) :
    IsZero (stalkH (pr₂ n m) p M (s.rank - 1)) := by
  have h := (s.fiber_cases hm).resolve_right (fun e => hz e.2.2)
  exact stalk_on s p M hp _ (by omega)

/-- A nonzero obstruction source forces the extremal fiber dimension,
one incident z-label, and distinct z-labels throughout this stratum. -/
theorem nonzero_source
    (h : ¬ IsZero ((Ringed.along s ((s.rank : ℤ) - 1)).obj (Affine.push (pr₂ n m) M))) :
    s.pfiber + 1 = s.rank ∧ s.swap.hits.card = 1 ∧ Function.Injective s.z :=
  (s.fiber_cases hm).resolve_left (fun hlt => h (along_zero s M _ (by omega)))

end IsoComm.V23.FiberBound
