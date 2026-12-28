import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Push

/-!
# Extension across triple collisions

We describe a regular function on an open of an affine integral scheme as a
rational function which is a fraction with invertible denominator in each local
ring. The algebraic extension argument below works with any family of pairs
of transverse divisors on a noetherian domain. It uses no normality assumption.

If extension fails, multiply the fraction by a scalar to obtain a proper
denominator ideal maximal among all such denominator ideals. That ideal is
prime, and cannot contain a transverse pair. Flat base change preserves
transversality, which is enough for the triple diagonals of the paper.
-/

namespace IsoComm

variable {A : Type*} [CommRing A] {F : Type*} [Field F] [Algebra A F]

/-- The open of ordered pairs of coordinates with no triple coincidence. -/
def noTriple {ι : Type*} (a b : ι → A) (P : Ideal A) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬(a i - a j ∈ P ∧ a i - a k ∈ P ∧ b i - b j ∈ P ∧ b i - b k ∈ P)

/-- A rational function is regular at each prime in the specified locus. -/
def RegularOn (U : Ideal A → Prop) (f : F) : Prop :=
  ∀ P : Ideal A, P.IsPrime → U P →
    ∃ s : A, s ∉ P ∧ ∃ r : A, algebraMap A F s * f = algebraMap A F r

/-- The ideal of denominators clearing the given fraction. -/
def denominators (A : Type*) [CommRing A] [Algebra A F] (f : F) : Ideal A where
  carrier := {s | ∃ r : A, algebraMap A F s * f = algebraMap A F r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro s t ⟨r, hr⟩ ⟨q, hq⟩
    exact ⟨r + q, by rw [map_add, map_add, add_mul, hr, hq]⟩
  smul_mem' := by
    rintro c s ⟨r, hr⟩
    exact ⟨c * r, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hr]⟩

lemma mem_denominators {f : F} {s : A} :
    s ∈ denominators A f ↔ ∃ r : A, algebraMap A F s * f = algebraMap A F r := Iff.rfl

lemma mem_denominators_mul {f : F} {s c : A} :
    s ∈ denominators A (algebraMap A F c * f) ↔ s * c ∈ denominators A f := by
  simp only [mem_denominators, map_mul, mul_assoc]

lemma denominators_le_mul (c : A) (f : F) :
    denominators A f ≤ denominators A (algebraMap A F c * f) := by
  intro s hs
  exact mem_denominators_mul.mpr (Ideal.mul_mem_right c _ hs)

lemma denominators_eq_top {f : F} :
    denominators A f = ⊤ ↔ ∃ r : A, algebraMap A F r = f := by
  rw [Ideal.eq_top_iff_one, mem_denominators, map_one, one_mul]
  exact exists_congr fun _ => eq_comm

/-- A nonzero element followed by a nonzerodivisor modulo it. -/
def Transverse (u v : A) : Prop :=
  u ≠ 0 ∧ ∀ a b : A, v * a = u * b → u ∣ a

/-- If both elements of a transverse pair clear the fraction, it is already global. -/
lemma Transverse.clear [IsDomain A] [IsFractionRing A F] {u v : A} (h : Transverse u v)
    {f : F} (hu : u ∈ denominators A f) (hv : v ∈ denominators A f) :
    ∃ r : A, algebraMap A F r = f := by
  obtain ⟨a, ha⟩ := mem_denominators.mp hu
  obtain ⟨b, hb⟩ := mem_denominators.mp hv
  have hcross : v * a = u * b := by
    apply IsFractionRing.injective A F
    rw [map_mul, map_mul, ← ha, ← hb, mul_left_comm]
  obtain ⟨c, hc⟩ := h.2 a b hcross
  refine ⟨c, ?_⟩
  have hu' : algebraMap A F u ≠ 0 := by
    rw [← map_zero (algebraMap A F)]
    exact (IsFractionRing.injective A F).ne h.1
  apply mul_left_cancel₀ hu'
  rw [ha, hc, map_mul]

/-- A non-global fraction has a scalar multiple with prime denominator ideal. -/
lemma exists_prime_denominators [IsNoetherianRing A] {f : F}
    (h : ¬ ∃ r : A, algebraMap A F r = f) :
    ∃ c : A, (denominators A (algebraMap A F c * f)).IsPrime := by
  let S : Set (Ideal A) := {I | ∃ c : A, I = denominators A (algebraMap A F c * f) ∧ I ≠ ⊤}
  have hS : S.Nonempty :=
    ⟨denominators A f, 1, by simp, mt denominators_eq_top.mp h⟩
  obtain ⟨P, ⟨c, rfl, hproper⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing A) S hS
  let g := algebraMap A F c * f
  refine ⟨c, hproper, ?_⟩
  intro x y hxy
  by_cases hy : y ∈ denominators A g
  · exact Or.inr hy
  left
  by_contra hx
  have hyt : denominators A (algebraMap A F y * g) ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, mem_denominators_mul, one_mul]
    exact hy
  have hyS : denominators A (algebraMap A F y * g) ∈ S :=
    ⟨y * c, by rw [map_mul, mul_assoc], hyt⟩
  exact hmax _ hyS (lt_of_le_not_ge (denominators_le_mul y g) fun hle =>
    hx (hle (mem_denominators_mul.mpr hxy)))

/-- Algebraic Hartogs lemma for an open whose omitted primes all contain a
transverse pair. -/
theorem hartogs_of_transverse [IsDomain A] [IsNoetherianRing A] [IsFractionRing A F]
    {U : Ideal A → Prop} (hU : ∀ P : Ideal A, P.IsPrime → ¬U P →
      ∃ u v : A, Transverse u v ∧ u ∈ P ∧ v ∈ P)
    {f : F} (hf : RegularOn U f) : ∃! r : A, algebraMap A F r = f := by
  suffices ∃ r : A, algebraMap A F r = f by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr, fun y hy => IsFractionRing.injective A F (hy.trans hr.symm)⟩
  by_contra h
  obtain ⟨c, hc⟩ := exists_prime_denominators h
  by_cases hU' : U (denominators A (algebraMap A F c * f))
  · obtain ⟨s, hs, hs'⟩ := hf _ hc hU'
    exact hs (denominators_le_mul c f (mem_denominators.mpr hs'))
  · obtain ⟨u, v, huv, hu, hv⟩ := hU _ hc hU'
    exact hc.ne_top (denominators_eq_top.mpr (huv.clear hu hv))

/-- Flat base change preserves a transverse pair, by the equational criterion. -/
theorem Transverse.baseChange {B : Type*} [CommRing B] [IsDomain B]
    [Algebra B A] [Nontrivial A] [Module.Flat B A] {u v : B} (h : Transverse u v) :
    Transverse (algebraMap B A u) (algebraMap B A v) := by
  constructor
  · rw [← map_zero (algebraMap B A)]
    exact (FaithfulSMul.algebraMap_injective B A).ne h.1
  intro a b hab
  have hrel : ∑ i : Fin 2, ![v, -u] i • ![a, b] i = 0 := by
    simp [Fin.sum_univ_two, Algebra.smul_def, hab]
  obtain ⟨n, w, z, hw, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have ha : a = ∑ j, w 0 j • z j := hw 0
  rw [ha]
  apply Finset.dvd_sum
  intro j _
  have ht : v * w 0 j = u * w 1 j := by
    simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using hz j
  obtain ⟨d, hd⟩ := h.2 _ _ ht
  rw [Algebra.smul_def, hd, map_mul, mul_assoc]
  exact dvd_mul_right _ _

open MvPolynomial

/-- Two distinct diagonals through one index are transverse. Substituting
`X i = X j` kills the first equation and leaves `X j - X k` nonzero. -/
lemma transverse_differences (K : Type*) [CommRing K] [IsDomain K] {ι : Type*}
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Transverse (X i - X j : MvPolynomial ι K) (X i - X k) := by
  classical
  refine ⟨sub_ne_zero.mpr (X_injective.ne hij), ?_⟩
  intro a b hab
  let g : ι → MvPolynomial ι K := fun l => if l = i then X j else X l
  have h0 : (X j - X k) * aeval g a = 0 := by
    simpa [g, hij.symm, hik.symm] using congrArg (aeval g) hab
  have hg : aeval g a = 0 :=
    (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (X_injective.ne hjk))
  have hd : ∀ l : ι, (X i - X j : MvPolynomial ι K) ∣ X l - g l := by
    intro l
    by_cases hl : l = i
    · simp [g, hl]
    · simp [g, hl]
  simpa only [aeval_X_left_apply, hg, sub_zero] using dvd_aeval_sub_of_forall_dvd_sub a hd

/-- Extension across all triple collisions. Only flatness in the second
coordinates is required, and there is no hypothesis on the first coordinates. -/
theorem hartogs {ι : Type*} (K : Type*) [CommRing K] [IsDomain K]
    [IsDomain A] [IsNoetherianRing A] [IsFractionRing A F]
    [Algebra (MvPolynomial ι K) A] [Module.Flat (MvPolynomial ι K) A]
    (a : ι → A) {f : F}
    (hf : RegularOn (noTriple a (fun i => algebraMap (MvPolynomial ι K) A (X i))) f) :
    ∃! r : A, algebraMap A F r = f := by
  refine hartogs_of_transverse ?_ hf
  intro P _ hP
  unfold noTriple at hP
  push Not at hP
  obtain ⟨i, j, k, hij, hik, hjk, _, _, hu, hv⟩ := hP
  refine ⟨_, _, (transverse_differences K hij hik hjk).baseChange, ?_, ?_⟩
  · rw [map_sub]
    exact hu
  · rw [map_sub]
    exact hv

end IsoComm
