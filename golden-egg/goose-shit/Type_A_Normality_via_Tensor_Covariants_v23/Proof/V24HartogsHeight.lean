import Proof.Sections
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-!
# Prime denominator ideals on a normal domain

A prime ideal of denominators in a Noetherian normal domain has height one.
Indeed, multiplication by a nonintegral fraction cannot preserve a nonzero
finite ideal, by the determinant trick. A denominator whose numerator escapes
the prime therefore cuts out that prime as a minimal prime.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {A : Type u} [CommRing A] [IsDomain A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]

lemma denominator_nonzero (A : Type u) [CommRing A] [IsDomain A]
    {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K] (f : K) :
    ∃ a ∈ denominators A f, a ≠ (0 : A) := by
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) f
  refine ⟨s, mem_denominators.mpr ⟨r, ?_⟩, nonZeroDivisors.ne_zero s.property⟩
  rw [mul_comm]
  exact e

variable [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- A non-global fraction has a denominator whose corresponding numerator
does not belong to the denominator ideal. -/
lemma numerator_outside {f : K} (h : denominators A f ≠ ⊤) :
    ∃ a b : A, a ∈ denominators A f ∧ algebraMap A K a * f = algebraMap A K b ∧
      b ∉ denominators A f := by
  let D := denominators A f
  let N := Submodule.map (Algebra.linearMap A K) D
  have hn : N ≠ ⊥ := by
    obtain ⟨a, ha, ha₀⟩ := denominator_nonzero A f
    rw [Submodule.ne_bot_iff]
    exact ⟨_, ⟨a, ha, rfl⟩, (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha₀⟩
  have hfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian D)
  by_contra! hf
  apply h
  apply denominators_eq_top.mpr
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply isIntegral_of_smul_mem_submodule N hn hfg f
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, e⟩ := mem_denominators.mp ha
  exact ⟨b, hf a b ha e, e.symm.trans (mul_comm _ _)⟩

/-- Prime denominator ideals have height exactly one. -/
theorem prime_denominator_height {f : K} (h : (denominators A f).IsPrime) :
    (denominators A f).height = 1 := by
  obtain ⟨a, b, ha, he, hb⟩ := numerator_outside h.ne_top
  have hmin : denominators A f ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨h, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)⟩, ?_⟩
    rintro Q ⟨hQ, hQa⟩ hQD s hs
    obtain ⟨t, ht⟩ := mem_denominators.mp hs
    have e : s * b = a * t := by
      apply IsFractionRing.injective A K
      rw [map_mul, map_mul, ← he, ← ht, mul_left_comm]
    apply (hQ.mem_or_mem ?_).resolve_right (fun h' => hb (hQD h'))
    rw [e]
    exact Ideal.mul_mem_right _ _ (hQa (Ideal.subset_span (Set.mem_singleton a)))
  apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin)
  by_contra! hlt
  have hd : (denominators A f).height = 0 := by simpa using hlt
  have hd' := Ideal.height_eq_zero_iff_eq_bot.mp hd
  obtain ⟨a, ha, hne⟩ := denominator_nonzero A f
  exact hne (Ideal.mem_bot.mp (hd' ▸ ha))

end IsoComm.V23.Hartogs
