import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Descent of integral closedness along ring retractions

A fraction integral over the smaller ring becomes an element of the larger one.
To descend that element it suffices to apply the retraction to its
denominator-cleared equation. Extending the retraction to fraction fields is
neither required nor generally possible.
-/

namespace IsoComm

/-- An embedding that reflects divisibility in a normal domain has
an integrally closed source. -/
theorem integrallyClosed_of_dvd {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [IsIntegrallyClosed B] (i : A →+* B) (hi : Function.Injective i)
    (hd : ∀ u v : A, i v ∣ i u → v ∣ u) : IsIntegrallyClosed A := by
  let : IsDomain A := hi.isDomain i
  let g := (algebraMap B (FractionRing B)).comp i
  have hg : Function.Injective g :=
    (IsFractionRing.injective B (FractionRing B)).comp hi
  let f : FractionRing A →+* FractionRing B := IsFractionRing.lift hg
  have hf (a : A) : f (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (i a) := IsFractionRing.lift_algebraMap hg a
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro z hz
  have hz' : IsIntegral B (f z) :=
    hz.map_of_comp_eq i f (RingHom.ext (fun a => (hf a).symm))
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz'
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective A z
  have hv' : algebraMap A (FractionRing A) v ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  have heq : z * algebraMap A (FractionRing A) v = algebraMap A (FractionRing A) u :=
    (eq_div_iff hv').mp huv.symm
  have hbi : b * i v = i u := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hb, ← hf v, ← hf u, ← map_mul, heq]
  obtain ⟨c, hc⟩ := hd u v ⟨b, by rw [mul_comm, hbi]⟩
  refine ⟨c, mul_right_cancel₀ hv' ?_⟩
  rw [heq, ← map_mul, mul_comm, hc]

/-- A ring retract of an integrally closed domain is integrally closed. -/
theorem integrallyClosed_retract {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [IsIntegrallyClosed B] (i : A →+* B) (r : B →+* A)
    (hi : Function.LeftInverse r i) : IsIntegrallyClosed A := by
  apply integrallyClosed_of_dvd i hi.injective
  intro u v h
  simpa only [hi u, hi v] using map_dvd r h

end IsoComm
