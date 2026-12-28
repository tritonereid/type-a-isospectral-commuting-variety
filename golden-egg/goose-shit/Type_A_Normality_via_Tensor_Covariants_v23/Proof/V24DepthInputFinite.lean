import Proof.V24DepthInputPolynomial
import Proof.V24DepthInputDimension
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# The codimension of a finite flat family on the plane

The comparison holds at every prime of the family, so in particular
every irreducible component has codimension two.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

open Ideal Polynomial

lemma minimal_quotient {I Q : Ideal R} (h : Q ∈ I.minimalPrimes) :
    Q.map (Ideal.Quotient.mk I) ∈ minimalPrimes (R ⧸ I) := by
  change _ ∈ (⊥ : Ideal (R ⧸ I)).minimalPrimes
  rw [← Ideal.map_quotient_self I,
    Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_idem]
  exact Set.mem_image_of_mem _ h

lemma finite_flat_height [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.Finite R S] [Module.Flat R S] (P : Ideal S) [P.IsPrime] :
    P.height = (P.under R).height := by
  have hm := Ideal.IsIntegral.mem_minimalPrimes_map_under (R:=R) P
  have h' := minimal_quotient hm
  have := h'.1.1
  rw [height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P,
    height_eq_zero_iff.mpr h', add_zero]

lemma monic_in_kernel {A : Type} [CommRing A] [Algebra R A]
    [Algebra R S] [Module.Finite R S] (g : A[X] →ₐ[R] S) :
    ∃ f : A[X], f.Monic ∧ g f = 0 := by
  obtain ⟨f,hf,he⟩ := Algebra.IsIntegral.isIntegral (R:=R) (g X)
  refine ⟨f.map (algebraMap R A), hf.map _, ?_⟩
  change Polynomial.aeval (g X) f = 0 at he
  rw [Polynomial.aeval_algHom_apply g, ← Polynomial.aeval_map_algebraMap A,
    Polynomial.aeval_X_left] at he
  exact he

variable [IsNoetherianRing R]
variable (I : Ideal (plane R)) [Module.Finite R (plane R ⧸ I)]

include I in
theorem relative_height (Q : Ideal (plane R)) [Q.IsPrime] (h : I ≤ Q) :
    Q.height = (Q.under R).height + 2 := by
  let e := (splitPlane R).symm
  let P := Q.comap e.toRingHom
  have : P.IsPrime := inferInstanceAs ((Q.comap e.toRingHom).IsPrime)
  let g := (Ideal.Quotient.mkₐ R I).comp e.toAlgHom
  obtain ⟨u,hu,hgu⟩ := monic_in_kernel g
  obtain ⟨v,hv,hgv⟩ := monic_in_kernel (g.comp (IsScalarTower.toAlgHom R R[X] R[X][X]))
  have huP : u ∈ P := h (Ideal.Quotient.eq_zero_iff_mem.mp hgu)
  have hvP : v ∈ (P.under R[X]) := h (Ideal.Quotient.eq_zero_iff_mem.mp hgv)
  have hP : P.height = Q.height := e.toRingEquiv.height_comap Q
  have he : P.under R = Q.under R := by
    ext r
    change e (algebraMap R R[X][X] r) ∈ Q ↔ algebraMap R (plane R) r ∈ Q
    rw [e.commutes]
  rw [← hP, line_height P hu huP, line_height _ hv hvP, under_under, he,
    add_assoc, one_add_one_eq_two]

variable [Module.Flat R (plane R ⧸ I)]

theorem codimension (Q : Ideal (plane R)) [Q.IsPrime] (h : I ≤ Q) :
    Q.height = (Q.map (Ideal.Quotient.mk I)).height + 2 := by
  let P := Q.map (Ideal.Quotient.mk I)
  have : P.IsPrime := map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have e : P.under (plane R) = Q := Ideal.comap_map_mk h
  have he : P.under R = Q.under R := by rw [← e, under_under]
  rw [relative_height I Q h, finite_flat_height (R:=R) P, he]

theorem component_height (Q : Ideal (plane R)) (h : Q ∈ I.minimalPrimes) :
    Q.height = 2 := by
  have := h.1.1
  have hm := minimal_quotient h
  have := hm.1.1
  rw [codimension I Q h.1.2, height_eq_zero_iff.mpr hm, zero_add]

end IsoComm.V23.DepthInput
