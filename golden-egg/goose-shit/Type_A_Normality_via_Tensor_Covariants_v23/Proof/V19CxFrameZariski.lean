import Proof.V19CxFrameBasisLoc
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Zariski coverage by normalized monomial charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


variable (I : Ideal (Plane T)) [Module.Finite T (Plane T ⧸ I)] [Module.Projective T (Plane T ⧸ I)]

theorem at_prime (n : ℕ) (p : PrimeSpectrum T)
    (h : Module.rankAtStalk (Plane T ⧸ I) p = m) :
    ∃ i : Fin (count n m), BasisAt (baseIdeal (Localization.AtPrime p.asIdeal) I)
      (index n m i).val := by
  let e := quotientLoc p.asIdeal.primeCompl I
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (Plane T ⧸ I)) :=
    Module.free_of_flat_of_isLocalRing
  have := Module.Free.of_equiv e
  have := Module.Finite.equiv e
  exact cover_local n _ (e.finrank_eq.symm.trans h)

theorem neighborhood (n : ℕ) (p : PrimeSpectrum T)
    (h : Module.rankAtStalk (Plane T ⧸ I) p = m) :
    ∃ s ∉ p.asIdeal, ∃ i : Fin (count n m),
      BasisAt (baseIdeal (Localization.Away s) I) (index n m i).val := by
  have := Module.finitePresentation_of_projective T (Plane T ⧸ I)
  obtain ⟨i,hi⟩ := at_prime I n p h
  obtain ⟨s,hs,he⟩ := basis_neighborhood I _ p.asIdeal hi
  exact ⟨s,hs,i,he⟩

theorem cover (n : ℕ) (h : ∀ p : PrimeSpectrum T, Module.rankAtStalk (Plane T ⧸ I) p = m) :
    Ideal.span {s : T | ∃ i : Fin (count n m),
      BasisAt (baseIdeal (Localization.Away s) I) (index n m i).val} = ⊤ := by
  by_contra ht
  obtain ⟨P,hP,hsub⟩ := Ideal.exists_le_maximal _ ht
  obtain ⟨s,hs,hb⟩ := neighborhood I n ⟨P,inferInstance⟩ (h _)
  exact hs (hsub (Ideal.subset_span hb))

end IsoComm.V19.Hilb.Frame

