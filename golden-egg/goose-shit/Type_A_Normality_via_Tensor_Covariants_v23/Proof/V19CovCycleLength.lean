import Proof.V19CovCycleTrace
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Recovering the multiplicities of a finite scheme from its trace functional

If the trace of multiplication agrees with a sum of evaluations, these
evaluations give all the support points, each with the length of its stalk.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Module
open scoped Classical

variable {k E : Type*} [Field k] [CommRing E] [Algebra k E]

def point (f : E →ₐ[k] k) : PrimeSpectrum E :=
  ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩

lemma eval_zero (f : E →ₐ[k] k) (y : E) (h : algebraMap E (loc (point f)) y = 0) :
    f y = 0 := by
  obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (point f).asIdeal.primeCompl _ y).mp h
  have hn : f m.val ≠ 0 := m.property
  exact (mul_eq_zero.mp ((map_mul f m.val y).symm.trans
    ((congrArg f hm).trans (map_zero _)))).resolve_left hn

lemma eval_projector [DiscreteTopology (PrimeSpectrum E)] (f : E →ₐ[k] k) (p : PrimeSpectrum E) :
    f (projector p) = if point f = p then 1 else 0 := by
  by_cases he : point f = p
  · subst p
    have hz := eval_zero f (projector (point f) - 1) (by simp [projector_eq])
    simpa [sub_eq_zero] using hz
  · simp [he,eval_zero f (projector p) (by simp [projector_eq,he])]

variable [CharZero k] [IsAlgClosed k] [Module.Finite k E]
    {ι : Type*} [Fintype ι] (f : ι → E →ₐ[k] k)
    (h : ∀ x, LinearMap.trace k E (LinearMap.mul k E x) = ∑ i, f i x)

def multiplicity (p : PrimeSpectrum E) : ℕ :=
  (Finset.univ.filter fun i => point (f i) = p).card

include h in
theorem length_eq (p : PrimeSpectrum E) :
    Module.length (loc p) (loc p) = (multiplicity f p : ℕ∞) := by
  have : IsArtinianRing E := .of_finite k _
  have := loc_finite k p
  rw [local_length k]
  apply congrArg (Nat.cast : ℕ → ℕ∞)
  apply Nat.cast_injective (R:=k)
  rw [← trace_projector,h]
  simp [eval_projector,multiplicity]

include h in
theorem surjective : Function.Surjective fun i => point (f i) := by
  intro p
  have hp : 0 < Module.length (loc p) (loc p) := Module.length_pos
  rw [length_eq f h p] at hp
  have ht : 0 < multiplicity f p := by exact_mod_cast hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ht
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

end IsoComm.V19.Hilb.Cycle
