import Proof.V19CovStrictNoether
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Normalization parameters detect derivations on a prime quotient

In a finite integral extension, strict prime chains lift above an
arbitrary prime. We use the resulting dimension equality both on the
chart and for Noether normalization.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open MvPolynomial
open scoped Classical nonZeroDivisors
variable {k B C : Type*} [Field k] [CommRing B] [CommRing C]

lemma integral_coheight [Algebra B C] [Algebra.IsIntegral B C] (q : PrimeSpectrum C) :
    Order.coheight q = Order.coheight (PrimeSpectrum.comap (algebraMap B C) q) := by
  apply Order.coheight_eq_of_strictMono
  · intro a b h
    exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal a b).mpr h)
  · intro a b h
    obtain ⟨Q,hQ,hQ',he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      b.asIdeal a.asIdeal h.le
    have e : PrimeSpectrum.comap (algebraMap B C) (⟨Q,hQ'⟩ : PrimeSpectrum C) = b :=
      PrimeSpectrum.ext he
    refine ⟨⟨Q,hQ'⟩,lt_of_le_of_ne hQ ?_,e⟩
    intro e'
    exact h.ne ((congrArg (PrimeSpectrum.comap (algebraMap B C)) e').trans e)

lemma integral_quot_dim (B : Type*) [CommRing B] [Algebra B C] [Algebra.IsIntegral B C]
    (q : Ideal C) [q.IsPrime] : ringKrullDim (C ⧸ q) = ringKrullDim (B ⧸ q.under B) := by
  have h := congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞))
    (integral_coheight (B := B) (⟨q,inferInstance⟩ : PrimeSpectrum C))
  rw [Order.coheight_eq_krullDim_Ici,Order.coheight_eq_krullDim_Ici] at h
  rw [ringKrullDim_quotient,ringKrullDim_quotient]
  exact h

lemma integral_dim (B C : Type*) [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    [Algebra B C] [Algebra.IsIntegral B C] [FaithfulSMul B C] :
    ringKrullDim C = ringKrullDim B := by
  have h := integral_coheight (B := B) (⊥ : PrimeSpectrum C)
  have he : PrimeSpectrum.comap (algebraMap B C) ⊥ = ⊥ :=
    PrimeSpectrum.ext (Ideal.under_bot B C)
  rw [he] at h
  rw [ringKrullDim,ringKrullDim,← Order.coheight_bot_eq_krullDim,
    ← Order.coheight_bot_eq_krullDim,h]

variable [Algebra k B]

lemma etale_zero {L : Type*} [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    [Algebra.FormallyEtale B L] (D : Derivation k L L) (h : ∀ x, D (algebraMap B L x) = 0) :
    D = 0 := by
  have hD : D.liftKaehlerDifferential = 0 := by
    apply (KaehlerDifferential.isBaseChange_of_formallyEtale k B L).algHom_ext'
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro x
    change D.liftKaehlerDifferential
      (KaehlerDifferential.map k k B L (KaehlerDifferential.D k B x)) = 0
    rw [KaehlerDifferential.map_D,Derivation.liftKaehlerDifferential_comp_D,h]
  apply Derivation.ext
  intro x
  rw [← Derivation.liftKaehlerDifferential_comp_D D x,hD]
  rfl

lemma descend (p : Ideal B) [p.IsPrime] (D : Derivation k B p.ResidueField)
    (h : ∀ x ∈ p, D x = 0) :
    ∃ E : Derivation k (B ⧸ p) p.ResidueField, ∀ x, E (Ideal.Quotient.mk p x) = D x := by
  let f := Ideal.Quotient.mkₐ k p
  obtain ⟨g,hg⟩ := Function.Surjective.hasRightInverse (Ideal.Quotient.mkₐ_surjective k p)
  have he {x y : B} (e : f x = f y) : D x = D y := by
    rw [← sub_eq_zero,← map_sub]
    exact h _ (Ideal.Quotient.eq_zero_iff_mem.mp (show f (x-y) = 0 by rw [map_sub,e,sub_self]))
  let E : Derivation k (B ⧸ p) p.ResidueField := {
    toFun := fun x => D (g x)
    map_add' := fun x y => (he (show f (g (x+y)) = f (g x + g y) by
        rw [hg _,map_add,hg _,hg _])).trans (map_add D _ _)
    map_smul' := fun c x => (he (show f (g (c • x)) = f (c • g x) by
        rw [hg _,map_smul,hg _])).trans (map_smul D.toLinearMap _ _)
    map_one_eq_zero' := (he (show f (g 1) = f 1 by rw [hg _, map_one])).trans D.map_one_eq_zero
    leibniz' := by
      intro x y
      change D (g (x*y)) = x • D (g y) + y • D (g x)
      rw [he (show f (g (x*y)) = f (g x * g y) by rw [hg _,map_mul,hg _,hg _]),D.leibniz]
      have he' (x : B ⧸ p) (u : p.ResidueField) : g x • u = x • u := by
        rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply B (B ⧸ p)]
        change algebraMap (B ⧸ p) p.ResidueField (f (g x)) * u = _
        rw [hg _]
      rw [he',he']
    }
  exact ⟨E,fun x => he (hg _)⟩


lemma detect [CharZero k] [IsDomain B] {s : ℕ}
    (f : MvPolynomial (Fin s) k →ₐ[k] B) (hi : Function.Injective f) (hf : f.Finite)
    {L : Type*} [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    [IsFractionRing B L] (D : Derivation k B L) (h : ∀ i, D (f (X i)) = 0) : D = 0 := by
  let R := MvPolynomial (Fin s) k
  let : Algebra R B := f.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite R B := hf
  have : Algebra.FormallyEtale R (FractionRing B) := Strict.frac_etale R B
  have : Algebra.FormallyEtale B (FractionRing B) := .of_isLocalization B⁰
  let e := IsLocalization.algEquiv B⁰ L (FractionRing B)
  obtain ⟨E,hE⟩ := Strict.extend (e.toLinearMap.compDer D)
  have hE' : E.compAlgebraMap R = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.compAlgebraMap_apply,IsScalarTower.algebraMap_apply R B,hE]
    change e (D (f (X i))) = 0
    rw [h,map_zero]
  have he : E = 0 := etale_zero (B := R) E (fun x => DFunLike.congr_fun hE' x)
  apply Derivation.ext
  intro x
  apply e.injective
  change e.toLinearMap.compDer D x = e 0
  rw [← hE,he,map_zero]
  rfl

lemma noether_params (k : Type*) [Field k] [CharZero k] [Algebra k B]
    [Algebra.FiniteType k B] (p : Ideal B) [p.IsPrime] :
    ∃ s : ℕ, ∃ z : Fin s → B, ringKrullDim (B ⧸ p) = (s : WithBot ℕ∞) ∧
      ∀ D : Derivation k B p.ResidueField, (∀ i, D (z i) = 0) → (∀ x ∈ p, D x = 0) → D = 0 := by
  obtain ⟨s,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg k (B ⧸ p)
  choose z hz using fun i => Ideal.Quotient.mk_surjective (f (X i))
  refine ⟨s,z,?_,?_⟩
  · let R := MvPolynomial (Fin s) k
    let : Algebra R (B ⧸ p) := f.toRingHom.toAlgebra
    have : Module.Finite R (B ⧸ p) := hf
    have : Module.IsTorsionFree R (B ⧸ p) := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
    rw [integral_dim R (B ⧸ p)]
    simp [R,ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card]
  · intro D hd hp
    obtain ⟨E,hE⟩ := descend p D hp
    have he : E = 0 := detect f hi hf E (fun i => by rw [← hz i,hE,hd])
    apply Derivation.ext
    intro x
    rw [← hE x,he]
    rfl

end IsoComm.V19.Hilb.Smooth
