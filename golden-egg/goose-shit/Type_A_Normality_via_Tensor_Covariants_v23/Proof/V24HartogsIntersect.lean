import Proof.V24HartogsHeight

/-!
# Intersection of localizations at the primes of height one

The localizations are actual subalgebras of an arbitrary fraction field.
No finiteness or dimension hypothesis on the set of height-one primes is used.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {A : Type u} [CommRing A] [IsDomain A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]

lemma mem_localization_iff (p : PrimeSpectrum A) (f : K) :
    f ∈ Localization.subalgebra.ofField K _ p.asIdeal.primeCompl_le_nonZeroDivisors ↔
      ∃ s : A, s ∉ p.asIdeal ∧ s ∈ denominators A f := by
  constructor
  · rintro ⟨r, s, hs, rfl⟩
    have h₀ : algebraMap A K s ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr (fun e => hs (e ▸ p.asIdeal.zero_mem))
    refine ⟨s, hs, mem_denominators.mpr ⟨r, ?_⟩⟩
    rw [mul_left_comm, mul_inv_cancel₀ h₀, mul_one]
  · rintro ⟨s, hs, h⟩
    obtain ⟨r, e⟩ := mem_denominators.mp h
    have h₀ : algebraMap A K s ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr (fun e => hs (e ▸ p.asIdeal.zero_mem))
    refine ⟨r, s, hs, ?_⟩
    rw [← e, mul_comm _ f, mul_assoc, mul_inv_cancel₀ h₀, mul_one]

variable [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- A Noetherian normal domain is the intersection of its height-one
localizations in its fraction field. -/
theorem iInf_height_one (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (K : Type v) [Field K]
    [Algebra A K] [IsFractionRing A K] :
    (⨅ p : {p : PrimeSpectrum A // p.asIdeal.height = 1},
      Localization.subalgebra.ofField K _ p.val.asIdeal.primeCompl_le_nonZeroDivisors) = ⊥ := by
  apply bot_unique
  intro f hf
  rw [Algebra.mem_bot]
  by_contra h
  obtain ⟨c, hc⟩ := exists_prime_denominators (A := A) (f := f) h
  let p : PrimeSpectrum A := ⟨denominators A (algebraMap A K c * f), hc⟩
  have hp : p.asIdeal.height = 1 := prime_denominator_height hc
  obtain ⟨s, hs, hsf⟩ := (mem_localization_iff p f).mp
    ((Algebra.mem_iInf.mp hf) ⟨p, hp⟩)
  exact hs (denominators_le_mul c f hsf)

/-- Rational functions regular at every prime of height one extend uniquely. -/
theorem extend_fraction {U : Ideal A → Prop}
    (hU : ∀ P : Ideal A, P.IsPrime → P.height = 1 → U P) {f : K} (hf : RegularOn U f) :
    ∃! r : A, algebraMap A K r = f := by
  have h : f ∈ (⊥ : Subalgebra A K) := by
    rw [← iInf_height_one, Algebra.mem_iInf]
    rintro ⟨p, hp⟩
    rw [mem_localization_iff]
    exact hf _ p.isPrime (hU _ p.isPrime hp)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp h
  exact ⟨r, hr, fun y hy => IsFractionRing.injective A K (hy.trans hr.symm)⟩

end IsoComm.V23.Hartogs
