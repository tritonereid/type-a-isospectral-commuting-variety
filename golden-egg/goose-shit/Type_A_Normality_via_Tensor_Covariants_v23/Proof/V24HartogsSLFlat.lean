import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Height-preserving lifts across a faithfully flat algebra

For a prime in the base, choose a minimal prime of its extension lying
over the given prime. Its image in the quotient is minimal and has height
zero, so the height formula for going-down gives equality of heights.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

variable {A : Type*} [CommRing A] [IsNoetherianRing A]
  (B : Type*) [CommRing B] [IsNoetherianRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

theorem lift_height (p : Ideal A) [p.IsPrime] :
    ∃ q : Ideal B, q.IsPrime ∧ q.comap (algebraMap A B) = p ∧ q.height = p.height := by
  let I := p.map (algebraMap A B)
  have hp : p ∈ (I.comap (algebraMap A B)).minimalPrimes := by
    unfold I
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  obtain ⟨q, hq, he⟩ := Ideal.exists_minimalPrimes_comap_eq (algebraMap A B) p hp
  have : q.IsPrime := hq.1.1
  have : q.LiesOver p := ⟨he.symm⟩
  refine ⟨q, inferInstance, he, ?_⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
  rw [Ideal.minimalPrimes_eq_comap] at hq
  obtain ⟨Q, hQ, hcomap⟩ := hq
  have hprime : Q.IsPrime := hQ.1.1
  change p.height + (q.map (Ideal.Quotient.mk I)).height = p.height
  rw [← hcomap, Ideal.map_comap_of_surjective (f := Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective,
    Ideal.height_eq_zero_iff.mpr hQ, add_zero]

end IsoComm.V23.Hartogs
