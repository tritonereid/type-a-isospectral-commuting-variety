import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Domain neighborhoods in the Noetherian case

A Noetherian ring whose localization at a prime is a domain is a domain on
some principal open neighborhood of that prime. Choose a maximal annihilator
among elements outside the prime. The chosen multiplier clears the
kernel of the localization map, yielding an injection of a principal
localization into the given local domain.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

universe u v
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A single multiplier outside `P` annihilates every element killed by
localization at `P`. -/
lemma uniform_annihilator (P : Ideal R) [P.IsPrime] :
    ∃ s : P.primeCompl, ∀ x : R, (∃ t : P.primeCompl, (t : R) * x = 0) → (s : R) * x = 0 := by
  let I : P.primeCompl → Ideal R := fun s => LinearMap.ker (LinearMap.mul R R (s : R))
  obtain ⟨_, ⟨s, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing R) (Set.range I) (Set.range_nonempty I)
  refine ⟨s, ?_⟩
  rintro x ⟨t, ht⟩
  have hle : I s ≤ I (s * t) := by
    intro y hy
    change (s : R) * y = 0 at hy
    change (s : R) * (t : R) * y = 0
    rw [mul_comm (s : R), mul_assoc, hy, mul_zero]
  have hle' : I (s * t) ≤ I s := by
    by_contra hn
    exact hmax _ (Set.mem_range_self (s * t)) (lt_of_le_not_ge hle hn)
  apply hle' (show x ∈ I (s * t) from ?_)
  change (s : R) * (t : R) * x = 0
  rw [mul_assoc, ht, mul_zero]

/-- A domain stalk has a principal domain neighborhood. -/
theorem domain_neighborhood (P : Ideal R) [P.IsPrime]
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P] [IsDomain S] :
    ∃ s : R, s ∉ P ∧ IsDomain (Localization.Away s) := by
  obtain ⟨s, hs⟩ := uniform_annihilator P
  have hu : IsUnit (algebraMap R S (s : R)) := IsLocalization.map_units S s
  let g : Localization.Away (s : R) →+* S := IsLocalization.Away.lift (s : R) hu
  have hg : Function.Injective g := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (s : R)) _ g
    intro x hx
    rw [show g (algebraMap R _ x) = algebraMap R S x from
      IsLocalization.Away.lift_eq _ _ _] at hx
    apply (IsLocalization.map_eq_zero_iff (Submonoid.powers (s : R)) _ x).mpr
    exact ⟨⟨s, Submonoid.mem_powers _⟩, hs x
      ((IsLocalization.map_eq_zero_iff P.primeCompl _ x).mp hx)⟩
  exact ⟨s, s.property, hg.isDomain g⟩

end IsoComm.V23.Hartogs
