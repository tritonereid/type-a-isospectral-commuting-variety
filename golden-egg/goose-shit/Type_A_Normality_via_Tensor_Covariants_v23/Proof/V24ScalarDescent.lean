import Proof.Retract
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Faithfully flat descent of integral closedness from an integral scheme -/

namespace IsoComm.V23.Scalars

/-- A faithfully flat algebra reflects divisibility by contraction of principal ideals. -/
lemma reflects_divisibility (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] (a b : A)
    (h : algebraMap A B b ∣ algebraMap A B a) : b ∣ a := by
  rw [← Ideal.mem_span_singleton,← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b})]
  rw [Ideal.mem_comap,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact h

theorem descent (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [IsDomain B] [IsIntegrallyClosed B] :
    IsIntegrallyClosed A := by
  apply integrallyClosed_of_dvd (algebraMap A B) _ (reflects_divisibility A B)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact zero_dvd_iff.mp (reflects_divisibility A B x 0 (by rw [map_zero,hx]))

end IsoComm.V23.Scalars
