import Proof.V19CovStrictNoether
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension and transcendence degree for affine domains

Use going up and incomparability for equality of coheights along
the finite injective map in Noether normalization.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Dimension
open Algebra
open scoped nonZeroDivisors

lemma dimension_integral (R A : Type*) [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    [Algebra R A] [Algebra.IsIntegral R A] [FaithfulSMul R A] :
    ringKrullDim A = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R A)
  have hf : StrictMono f := by
    intro x y h
    exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal x y).mpr h)
  have hu : ∀ x y, f x < y → ∃ z, x < z ∧ f z = y := by
    intro x y h
    obtain ⟨q,hx,hq,hy⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      y.asIdeal x.asIdeal h.le
    let z : PrimeSpectrum A := ⟨q,hq⟩
    have hz : f z = y := PrimeSpectrum.ext hy
    refine ⟨z,lt_of_le_of_ne (show x ≤ z from hx) ?_,hz⟩
    exact fun hh => h.ne ((congrArg f hh).trans hz)
  have hbot : f ⊥ = ⊥ := PrimeSpectrum.ext (Ideal.under_bot R A)
  rw [ringKrullDim,ringKrullDim,← Order.coheight_bot_eq_krullDim,
    ← Order.coheight_bot_eq_krullDim,Order.coheight_eq_of_strictMono f hf hu,hbot]

theorem affine (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ trdeg k A = d := by
  obtain ⟨d,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite R A := hf
  refine ⟨d,?_,?_⟩
  · rw [dimension_integral R A]
    simp [R,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,Nat.card_eq_fintype_card]
  · rw [← trdeg_add_eq k R,trdeg_eq_zero_iff.mpr (Algebra.IsIntegral.isAlgebraic (R:=R) (A:=A)),add_zero]
    simp [R]

theorem affine_fraction (k A L : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field L] [Algebra k L] [Algebra A L]
    [IsScalarTower k A L] [IsFractionRing A L] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ trdeg k L = d := by
  rw [← trdeg_add_eq k A,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic L A⁰),add_zero]
  exact affine k A

end IsoComm.V19.Hilb.Dimension
