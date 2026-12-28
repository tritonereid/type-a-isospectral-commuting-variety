import Proof.V19CovFiberTensor
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Measuring the dimension by derivations of a component field

Noether normalization provides independent parameters. The fraction
field is finite separable over their rational function field, so the
coordinate derivations lift along a formally étale map.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open scoped nonZeroDivisors
open MvPolynomial
variable {k B L : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

lemma integral_dim (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
  intro x y h
  exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal x y).mpr h)

lemma strict_of_components (A : Type*) [CommRing A] (d : ℕ)
    (h : ∀ Q : Ideal A, Q.IsPrime → ringKrullDim (A ⧸ Q) + 1 ≤ (d : WithBot ℕ∞)) :
    ringKrullDim A + 1 ≤ (d : WithBot ℕ∞) := by
  cases subsingleton_or_nontrivial A with
  | inl h => rw [ringKrullDim_eq_bot_of_subsingleton];simp
  | inr hA =>
    rw [ringKrullDim,Order.krullDim_eq_iSup_length,← WithBot.coe_one,← WithBot.coe_add,
      ENat.iSup_add,← WithBot.coe_natCast,WithBot.coe_le_coe,iSup_le_iff]
    intro p
    let Q := p.head.asIdeal
    have hQ := h Q p.head.isPrime
    let q : LTSeries (PrimeSpectrum.zeroLocus (R := A) Q) := {
      length := p.length
      toFun i := ⟨p i,p.monotone (Fin.zero_le i)⟩
      step := fun i => p.step i
    }
    have : Nonempty (PrimeSpectrum.zeroLocus (R := A) Q) := ⟨q.head⟩
    rw [ringKrullDim_quotient,Order.krullDim_eq_iSup_length,← WithBot.coe_one,
      ← WithBot.coe_add,← WithBot.coe_natCast,WithBot.coe_le_coe] at hQ
    exact le_trans (add_le_add_left (le_iSup (fun r : LTSeries (PrimeSpectrum.zeroLocus (R := A) Q) => (r.length : ℕ∞)) q) _) hQ

omit [CharZero k] in
lemma extend [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    [Algebra.FormallyEtale B L] (D : Derivation k B L) :
    ∃ D' : Derivation k L L, ∀ x, D' (algebraMap B L x) = D x := by
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale k B L
  let l := h.lift D.liftKaehlerDifferential
  refine ⟨l.compDer (KaehlerDifferential.D k L),fun x => ?_⟩
  change h.lift D.liftKaehlerDifferential (KaehlerDifferential.D k L (algebraMap B L x)) = _
  rw [← KaehlerDifferential.map_D k k B L,IsBaseChange.lift_eq,
    Derivation.liftKaehlerDifferential_comp_D]

attribute [local instance] FractionRing.liftAlgebra

lemma frac_etale (R A : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A] [Module.Finite R A] :
    Algebra.FormallyEtale R (FractionRing A) := by
  have : Algebra.FormallyEtale R (FractionRing R) :=
    Algebra.FormallyEtale.of_isLocalization R⁰
  have : Algebra.FormallyEtale (FractionRing R) (FractionRing A) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp R (FractionRing R) (FractionRing A)

theorem parameters (k B : Type*) [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] :
    ∃ s : ℕ, ∃ D : Fin s → Derivation k (FractionRing B) (FractionRing B),
      ∃ z : Fin s → B, ringKrullDim B ≤ (s : WithBot ℕ∞) ∧
        ∀ i j, D i (algebraMap B (FractionRing B) (z j)) = if j = i then 1 else 0 := by
  obtain ⟨s,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg k B
  let R := MvPolynomial (Fin s) k
  let : Algebra R B := f.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite R B := hf
  have : Algebra.FormallyEtale R (FractionRing B) := frac_etale R B
  let D (i : Fin s) : Derivation k R (FractionRing B) :=
    mkDerivation k (fun j => if j = i then 1 else 0)
  choose D' hD using fun i => extend (D i)
  refine ⟨s,D',fun j => algebraMap R B (X j),?_,fun i j => ?_⟩
  · refine (integral_dim R B).trans ?_
    simp [R,ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card]
  · rw [← IsScalarTower.algebraMap_apply R B (FractionRing B),hD]
    exact mkDerivation_X _ _ _

end IsoComm.V19.Hilb.Strict
