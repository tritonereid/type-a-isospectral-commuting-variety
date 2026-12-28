import Proof.V19HullTest

/-!
# Reduction of supported depth tests to prime cyclic modules

Use a prime filtration for each finite source module. For arbitrary
modules, pass from finite tests to all tests by dimension shifting.
-/

noncomputable section
namespace IsoComm.V19.Hull
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {R : Type} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
lemma in_prime_support (p : PrimeSpectrum R) :
    p ∈ Module.support R (R ⧸ p.asIdeal) := by
  rw [Module.support_eq_zeroLocus,Ideal.annihilator_quotient]
  exact (le_refl p.asIdeal)

omit [IsNoetherianRing R] in
lemma middle_ext (S : ShortComplex (Mod R)) (hS : S.ShortExact)
    (M : Mod R) (d : ℕ) (h₁ : Subsingleton (Ext S.X₁ M d))
    (h₃ : Subsingleton (Ext S.X₃ M d)) : Subsingleton (Ext S.X₂ M d) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,rfl⟩ := Ext.contravariant_sequence_exact₂ hS M x (h₁.elim _ _)
  rw [h₃.elim y 0,Ext.comp_zero]

lemma finite_prime (M : Mod R) (d : ℕ) (Z : Set (PrimeSpectrum R))
    (h : ∀ p ∈ Z, (d : ℕ∞) ≤ (p : PrimeSpectrum R).asIdeal.depth M)
    (T : Type) [AddCommGroup T] [Module R T] (ht : Module.Finite R T)
    (hs : Module.support R T ⊆ Z) : (d : ℕ∞) ≤ (ModuleCat.of R T).depth M := by
  induction ht using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton T =>
    apply le_sSup
    intro i _
    apply AddCommGrpCat.isZero_of_iff_subsingleton.mp
    apply ((extFunctor i).flip.obj M).map_isZero
    exact (ModuleCat.isZero_iff_subsingleton.mpr (show Subsingleton (ModuleCat.of R T) from
      inferInstance)).op
  | quotient T p e =>
    have hp := h p (hs (Module.support_subset_of_injective e.symm.toLinearMap e.symm.injective
      (in_prime_support p)))
    unfold Ideal.depth at hp
    exact le_trans hp (ModuleCat.depth_eq_of_linearEquiv
      ((Shrink.linearEquiv R (R ⧸ p.asIdeal)).trans e.symm) (LinearEquiv.refl R M)).le
  | exact L T U f g hf hg hex ih₁ ih₃ =>
    have h₁ := ih₁ ((Module.support_subset_of_injective f hf).trans hs)
    have h₃ := ih₃ ((Module.support_subset_of_surjective g hg).trans hs)
    let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext
      exact LinearMap.ext hex.apply_apply_eq_zero)
    have hS : S.ShortExact := by
      refine { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr hex
               mono_f := (ModuleCat.mono_iff_injective S.f).mpr hf
               epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg }
    apply le_sSup
    intro i hi
    exact middle_ext S hS M i
      (ModuleCat.subsingleton_ext_of_lt_depth (lt_of_lt_of_le hi h₁))
      (ModuleCat.subsingleton_ext_of_lt_depth (lt_of_lt_of_le hi h₃))

theorem depth_of_support (N M : Mod R) (d : ℕ)
    (h : ∀ p ∈ Module.support R N, (d : ℕ∞) ≤ (p : PrimeSpectrum R).asIdeal.depth M) :
    (d : ℕ∞) ≤ N.depth M := by
  apply le_sSup
  intro i hi
  apply finite_to_all N M d _ i (by simpa using hi)
  intro T hT hs j hj
  exact ModuleCat.subsingleton_ext_of_lt_depth (lt_of_lt_of_le
    (Nat.cast_lt.mpr hj) (finite_prime M d _ h T hT hs))

end IsoComm.V19.Hull

