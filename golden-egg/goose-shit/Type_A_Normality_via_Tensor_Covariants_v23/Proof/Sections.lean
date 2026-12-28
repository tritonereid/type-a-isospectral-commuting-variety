import Proof.Hartogs
import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# The restriction of the structure sheaf to the no-triple open

This file proves the sheaf version of the extension argument. It makes
explicit the passage from local fractions on the prime spectrum to a single
element in the fraction field by evaluating at the generic point.
-/

noncomputable section

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry MvPolynomial

namespace IsoComm

variable {A : Type*} [CommRing A] {ι : Type*}

/-- The open in Spec A on which the ordered pairs have no triple coincidence. -/
def noTripleOpen [Finite ι] (a b : ι → A) : Opens (PrimeSpectrum A) where
  carrier := {x | noTriple a b x.asIdeal}
  is_open' := by
    unfold noTriple
    simp_rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
    have hc (t : A) : IsClosed {x : PrimeSpectrum A | t ∈ x.asIdeal} := by
      have he : {x : PrimeSpectrum A | t ∈ x.asIdeal} = PrimeSpectrum.zeroLocus {t} := by
        ext x
        simp [PrimeSpectrum.mem_zeroLocus]
      rw [he]
      exact PrimeSpectrum.isClosed_zeroLocus _
    exact ((hc _).inter ((hc _).inter ((hc _).inter (hc _)))).isOpen_compl

@[simp] lemma mem_noTripleOpen [Finite ι] (a b : ι → A) (x : PrimeSpectrum A) :
    x ∈ noTripleOpen a b ↔ noTriple a b x.asIdeal := Iff.rfl

variable [IsDomain A]

local notation "Sec(" U ")" => (Functor.obj (ObjectProperty.FullSubcategory.obj (structureSheafInType A A))) (op U)

/-- A fraction of a section on any nonempty neighborhood is compatible
with its value at the generic point. -/
private lemma section_local_fraction {U : Opens (PrimeSpectrum A)} (hU : (⊥ : PrimeSpectrum A) ∈ U)
    (σ : Sec(U)) (x : U) :
    ∃ r s : A, ∃ (hs : s ∉ x.val.asIdeal) (hs₀ : s ∉ (⊥ : PrimeSpectrum A).asIdeal),
      σ.val x = LocalizedModule.mk r ⟨s, hs⟩ ∧
      σ.val ⟨(⊥ : PrimeSpectrum A), hU⟩ = LocalizedModule.mk r ⟨s, hs₀⟩ := by
  obtain ⟨V, hxV, i, r, s, hw⟩ := σ.property x
  have hV : (⊥ : PrimeSpectrum A) ∈ V :=
    ((PrimeSpectrum.le_iff_specializes _ x.val).mp bot_le).mem_open V.isOpen hxV
  obtain ⟨hs, hsx⟩ := hw ⟨x.val, hxV⟩
  obtain ⟨hs₀, hsx₀⟩ := hw ⟨(⊥ : PrimeSpectrum A), hV⟩
  exact ⟨r, s, hs, hs₀, hsx, hsx₀⟩

private lemma generic_eq {r s r' s' : A}
    (hs : s ∉ (⊥ : PrimeSpectrum A).asIdeal)
    (hs' : s' ∉ (⊥ : PrimeSpectrum A).asIdeal)
    (h : (LocalizedModule.mk r ⟨s, hs⟩ :
      LocalizedModule (⊥ : PrimeSpectrum A).asIdeal.primeCompl A) =
      LocalizedModule.mk r' ⟨s', hs'⟩) :
    s' * r = s * r' := by
  obtain ⟨⟨t, ht⟩, he⟩ := LocalizedModule.mk_eq.mp h
  have ht' : t ≠ 0 := fun heq => ht (by rw [heq]; exact Ideal.zero_mem _)
  exact mul_left_cancel₀ ht' he

/-- The restriction map from the coordinate ring is injective on every
open containing the generic point. -/
theorem injective_sections {U : Opens (PrimeSpectrum A)} (hU : (⊥ : PrimeSpectrum A) ∈ U) :
    Function.Injective (algebraMap A Sec(U)) := by
  intro r r' he
  have h := congrArg (fun s : Sec(U) => s.val ⟨(⊥ : PrimeSpectrum A), hU⟩) he
  have hone : 1 ∉ (⊥ : PrimeSpectrum A).asIdeal := Ideal.one_notMem _
  simpa using (generic_eq (r := r) (r' := r') hone hone h)

/-- A unique-extension property phrased in the fraction field implies
bijectivity of restriction on actual regular sections. -/
theorem bijective_sections_of_regularOn {U : Opens (PrimeSpectrum A)}
    (hU : (⊥ : PrimeSpectrum A) ∈ U)
    (h : ∀ f : FractionRing A,
      RegularOn (fun P : Ideal A => ∀ hp : P.IsPrime, (⟨P, hp⟩ : PrimeSpectrum A) ∈ U) f →
        ∃ r : A, algebraMap A (FractionRing A) r = f) :
    Function.Bijective (algebraMap A Sec(U)) := by
  refine ⟨injective_sections hU, ?_⟩
  intro σ
  obtain ⟨r, s, _, hs, _, hσ⟩ := section_local_fraction hU σ ⟨(⊥ : PrimeSpectrum A), hU⟩
  let φ := algebraMap A (FractionRing A)
  have hs' : φ s ≠ 0 := by
    rw [← map_zero φ]
    exact (IsFractionRing.injective A (FractionRing A)).ne
      (show s ≠ 0 from fun heq => hs (by rw [heq]; exact Ideal.zero_mem _))
  let f := φ r / φ s
  have hloc (x : U) : ∃ a t : A, ∃ ht : t ∉ x.val.asIdeal,
      σ.val x = LocalizedModule.mk a ⟨t, ht⟩ ∧ φ t * f = φ a := by
    obtain ⟨a, t, ht, ht₀, hσx, hσ₀⟩ := section_local_fraction hU σ x
    have he := generic_eq hs ht₀ (hσ.symm.trans hσ₀)
    refine ⟨a, t, ht, hσx, ?_⟩
    dsimp only [f]
    rw [← mul_div_assoc, div_eq_iff hs', ← map_mul, he, map_mul, mul_comm]
  obtain ⟨c, hc⟩ := h f (by
    intro P hp hx
    obtain ⟨a, t, ht, _, he⟩ := hloc ⟨⟨P, hp⟩, hx hp⟩
    exact ⟨t, ht, a, he⟩)
  refine ⟨c, Subtype.ext (funext fun x => ?_)⟩
  obtain ⟨a, t, ht, hσx, he⟩ := hloc x
  have htc : t * c = a := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hc]
    exact he
  rw [hσx]
  exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, htc]⟩

/-- Bijective restriction of sections on Spec A for an open whose complement
is cut out locally by transverse pairs. -/
theorem hartogs_sections_of_transverse [IsNoetherianRing A] (U : Opens (PrimeSpectrum A))
    (h : ∀ p : PrimeSpectrum A, p ∉ U →
      ∃ u v : A, Transverse u v ∧ u ∈ p.asIdeal ∧ v ∈ p.asIdeal) :
    Function.Bijective ((Spec.structureSheaf A).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  have hU : (⊥ : PrimeSpectrum A) ∈ U := by
    by_contra hbot
    obtain ⟨u, v, huv, hu, _⟩ := h _ hbot
    exact huv.1 (Ideal.mem_bot.mp hu)
  have hb : Function.Bijective (algebraMap A Sec(U)) := by
    apply bijective_sections_of_regularOn hU
    intro f hf
    refine (hartogs_of_transverse ?_ hf).exists
    intro P hp hP
    exact h ⟨P, hp⟩ (fun hx => hP fun _ => hx)
  have ht : Function.Bijective (algebraMap A Sec(⊤)) :=
    StructureSheaf.algebraMap_obj_top_bijective
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := ht.surjective x
    obtain ⟨b, rfl⟩ := ht.surjective y
    exact congrArg (algebraMap A Sec(⊤)) (hb.injective hxy)
  · intro σ
    obtain ⟨a, ha⟩ := hb.surjective σ
    exact ⟨algebraMap A Sec(⊤) a, ha⟩

/-- Extension and uniqueness in the structure sheaf on the no-triple open. -/
theorem hartogs_sections [Finite ι] (K : Type*) [CommRing K] [IsDomain K]
    [IsNoetherianRing A] [Algebra (MvPolynomial ι K) A] [Module.Flat (MvPolynomial ι K) A]
    (a : ι → A) :
    Function.Bijective ((Spec.structureSheaf A).obj.map
      (homOfLE (show noTripleOpen a (fun i => algebraMap (MvPolynomial ι K) A (X i)) ≤ ⊤
        from le_top)).op) := by
  apply hartogs_sections_of_transverse
  intro p hp
  rw [mem_noTripleOpen] at hp
  unfold noTriple at hp
  push Not at hp
  obtain ⟨i, j, k, hij, hik, hjk, _, _, hu, hv⟩ := hp
  refine ⟨_, _, (transverse_differences K hij hik hjk).baseChange, ?_, ?_⟩
  · rw [map_sub]
    exact hu
  · rw [map_sub]
    exact hv

end IsoComm
