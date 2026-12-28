import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module

/-!
# Acyclicity and saturation with a prescribed exceptional set

Let a bounded complex of modules over a noetherian ring be exact in positive
degrees off V(I). Assume depth at least i+1 on the degree-i term at every
prime in V(I). Then the complex is exact in positive degrees everywhere, its
degree-zero cokernel has no sections supported on V(I), and the same depth
bounds hold on the successive cokernels.

We give both the local and ideal-depth versions, and prove the latter also
from regular sequences. No hypothesis on the projective dimensions or the
finite generation of the terms is needed for the Ext-depth versions.
-/

noncomputable section

open CategoryTheory

universe u

namespace IsoComm.Acyclic

variable {R : Type u} [CommRing R] {M N T : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup T] [Module R T]

/-- An element of a module vanishes away from V(I). -/
def Supported (I : Ideal R) (x : M) : Prop :=
  ∀ a ∈ I, ∃ k : ℕ, a ^ k • x = 0

/-- A submodule is saturated if its quotient has no elements supported on V(I). -/
def Saturated (I : Ideal R) (p : Submodule R M) : Prop :=
  ∀ x : M, (∀ a ∈ I, ∃ k : ℕ, a ^ k • x ∈ p) → x ∈ p

/-- The Ext-depth bound for the third term of a short exact sequence. -/
lemma depth_step (I : Ideal R) (i : ℕ) (f : M →ₗ[R] N) (g : N →ₗ[R] T)
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hM : ((i+2 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R M))
    (hN : ((i+1 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R N)) :
    ((i+1 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R T) := by
  let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg hf hg
  refine le_trans (le_inf hN ?_) (ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{u} (R ⧸ I))) S hS)
  calc
    ((i+1 : ℕ) : ℕ∞) = ((i+2 : ℕ) : ℕ∞) - 1 := by
      rw [← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub]
      simp
    _ ≤ I.depth (ModuleCat.of R M) - 1 := tsub_le_tsub_right hM _

/-- If an associated prime contains I, then Hom(R/I,M) is nonzero. -/
lemma depth_zero_of_associated [IsNoetherianRing R] {I P : Ideal R}
    (hP : IsAssociatedPrime P M) (hI : I ≤ P) :
    I.depth (ModuleCat.of R M) = 0 := by
  obtain ⟨hp,x,hx⟩ := isAssociatedPrime_iff.mp hP
  have hx' : x ≠ 0 := by
    intro he
    apply hp.ne_top
    rw [hx, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton, he, smul_zero]
    exact Submodule.zero_mem _
  have hker : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R M x) := by
    intro r hr
    have ht := hI hr
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at ht
    exact ht
  let l := I.liftQ (LinearMap.toSpanSingleton R M x) hker
  have hl : l ≠ 0 := by
    intro h
    have he : (1 : R) • x = 0 := DFunLike.congr_fun h (I.mkQ 1)
    exact hx' (by simpa using he)
  unfold Ideal.depth
  rw [ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv R (R ⧸ I)) (LinearEquiv.refl R M)]
  apply (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).mpr
  exact ⟨l, 0, hl⟩

/-- By maximality of annihilators the support condition can be tested at
associated primes, without assuming M finite. -/
lemma exists_associated [IsNoetherianRing R] {I : Ideal R} {x : M}
    (h : Supported I x) (hne : x ≠ 0) :
    ∃ P : Ideal R, IsAssociatedPrime P M ∧ I ≤ P := by
  obtain ⟨P, hp, hx⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hne
  refine ⟨P, hp, fun a ha => ?_⟩
  obtain ⟨k,hk⟩ := h a ha
  exact hp.isPrime.mem_of_pow_mem k (hx (Submodule.mem_colon_singleton.mpr hk))

/-- The depth properties used in descending induction. -/
structure Criterion (I : Ideal R) (B : ℕ → ModuleCat.{u} R → Prop) : Prop where
  trivial : ∀ (i : ℕ) (M : ModuleCat.{u} R), Subsingleton M → B i M
  detects : ∀ (i : ℕ) (M : ModuleCat.{u} R), B i M → ∀ x : M, Supported I x → x = 0
  step : ∀ (i : ℕ) (M N T : ModuleCat.{u} R) (f : M →ₗ[R] N) (g : N →ₗ[R] T),
    Function.Exact f g → Function.Injective f → Function.Surjective g →
      B (i+1) M → B i N → B i T

/-- Ideal-depth bounds. -/
def Bound (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) : Prop :=
  ((i+1 : ℕ) : ℕ∞) ≤ I.depth M

/-- Depth in the localizations at primes containing I. -/
def LocalBound (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
    ((i+1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M))

theorem bound_criterion [IsNoetherianRing R] (I : Ideal R) : Criterion I (Bound I) where
  trivial i M hm := by
    rw [Bound, I.depth_eq_top_of_subsingleton M]
    exact le_top
  detects i M h x hx := by
    by_contra he
    obtain ⟨P,hp,hi⟩ := exists_associated hx he
    have h0 : I.depth M = 0 := depth_zero_of_associated hp hi
    rw [Bound, h0] at h
    exact (by simp : ¬ ((i+1 : ℕ) : ℕ∞) ≤ 0) h
  step i M N T f g hfg hf hg hM hN := depth_step I i f g hfg hf hg hM hN

theorem localBound_criterion [IsNoetherianRing R] (I : Ideal R) :
    Criterion I (LocalBound I) where
  trivial i M hm := by
    intro P _ _
    rw [IsLocalRing.depth_eq_top_of_subsingleton]
    exact le_top
  detects i M h x hx := by
    by_contra he
    obtain ⟨P,hp,hi⟩ := exists_associated hx he
    have := hp.isPrime
    have hloc := Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
    have h0 := depth_zero_of_associated (AssociatedPrimes.mem_iff.mp hloc) le_rfl
    specialize h P hi
    rw [IsLocalRing.depth, h0] at h
    exact (by simp : ¬ ((i+1 : ℕ) : ℕ∞) ≤ 0) h
  step i M N T f g hfg hf hg hM hN := by
    intro P _ hi
    exact depth_step _ i (LocalizedModule.map P.primeCompl f) (LocalizedModule.map P.primeCompl g)
      (LocalizedModule.map_exact P.primeCompl f g hfg)
      (LocalizedModule.map_injective P.primeCompl f hf)
      (LocalizedModule.map_surjective P.primeCompl g hg) (hM P hi) (hN P hi)

variable {I : Ideal R} {B : ℕ → ModuleCat.{u} R → Prop}

/-- Depth at least one rules out new boundaries supported on V(I). -/
lemma Criterion.saturated (hB : Criterion I B) (i : ℕ) (p : Submodule R M)
    (h : B i (ModuleCat.of R (M ⧸ p))) : Saturated I p := by
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply hB.detects i _ h (p.mkQ x)
  intro a ha
  obtain ⟨k,hk⟩ := hx a ha
  refine ⟨k, ?_⟩
  rw [← map_smul]
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Exactness at the middle term identifies the prior cokernel with the image,
allowing one to propagate the depth bound to the next cokernel. -/
lemma Criterion.cokernel (hB : Criterion I B) (i : ℕ)
    (f : M →ₗ[R] N) (g : N →ₗ[R] T) (hfg : Function.Exact f g)
    (hN : B (i+1) (ModuleCat.of R (N ⧸ LinearMap.range f))) (hT : B i (ModuleCat.of R T)) :
    B i (ModuleCat.of R (T ⧸ LinearMap.range g)) := by
  let j := (LinearMap.range f).liftQ g hfg.linearMap_ker_eq.ge
  have hj : Function.Injective j := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ g _ hfg.linearMap_ker_eq.le)
  have he : Function.Exact j (LinearMap.range g).mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(LinearMap.range f).mkQ y, rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := (LinearMap.range f).mkQ_surjective y
      exact ⟨y,rfl⟩
  exact hB.step i _ _ _ j _ he hj (Submodule.mkQ_surjective _) hN hT

variable (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
  (d : ∀ i, K (i+1) →ₗ[R] K i)

/-- All positive homology classes vanish off V(I). -/
def ExactOff (I : Ideal R) : Prop :=
  ∀ i x, d i x = 0 → ∀ a ∈ I, ∃ k : ℕ, a ^ k • x ∈ LinearMap.range (d (i+1))

/-- Exactness in all positive degrees together with saturation and the original
depth bound on every successive cokernel, including H₀. -/
structure Conclusion (I : Ideal R) (B : ℕ → ModuleCat.{u} R → Prop) : Prop where
  exact : ∀ i, Function.Exact (d (i+1)) (d i)
  saturated : ∀ i, Saturated I (LinearMap.range (d i))
  bound : ∀ i, B i (ModuleCat.of R (K i ⧸ LinearMap.range (d i)))

/-- The acyclicity lemma, abstracted over the two depth criteria. -/
theorem Criterion.acyclic (hB : Criterion I B)
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (hoff : ExactOff K d I) (hdepth : ∀ i, B i (ModuleCat.of R (K i))) :
    Conclusion K d I B := by
  let Q (i : ℕ) := ModuleCat.of R (K i ⧸ LinearMap.range (d i))
  have he : ∀ i, B (i+1) (Q (i+1)) → Function.Exact (d (i+1)) (d i) := by
    intro i ih
    refine LinearMap.exact_iff.mpr (le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (hcomp i)))
    intro x hx
    exact hB.saturated (i+1) _ ih x (hoff i x hx)
  obtain ⟨N,hN⟩ := hbd
  have hz : ∀ i ≥ N, B i (Q i) := by
    intro i hi
    have := hN i hi
    exact hB.trivial i _ (Submodule.mkQ_surjective _).subsingleton
  have hq : ∀ i, B i (Q i) := by
    intro i
    rcases le_total N i with hi | hi
    · exact hz i hi
    refine Nat.decreasingInduction (motive := fun j _ => B j (Q j)) ?_ (hz N le_rfl) hi
    intro j _ ih
    exact hB.cokernel j _ _ (he j ih) ih (hdepth j)
  exact ⟨fun i => he i (hq _), fun i => hB.saturated i _ (hq i), hq⟩

theorem acyclic_depth [IsNoetherianRing R]
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (hoff : ExactOff K d I) (hdepth : ∀ i, Bound I i (ModuleCat.of R (K i))) :
    Conclusion K d I (Bound I) :=
  (bound_criterion I).acyclic K d hcomp hbd hoff hdepth

theorem acyclic_local [IsNoetherianRing R]
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (hoff : ExactOff K d I) (hdepth : ∀ i, LocalBound I i (ModuleCat.of R (K i))) :
    Conclusion K d I (LocalBound I) :=
  (localBound_criterion I).acyclic K d hcomp hbd hoff hdepth

open RingTheory.Sequence CategoryTheory.Abelian CategoryTheory.Limits

/-- A weakly regular sequence in the annihilator of N kills low Ext groups.
This direction does not require finite generation or the condition IM ≠ M. -/
lemma ext_vanish (N M : ModuleCat.{u} R) (rs : List R)
    (hmem : ∀ a ∈ rs, a ∈ Module.annihilator R N)
    (hreg : IsWeaklyRegular M rs) :
    ∀ j < rs.length, Subsingleton (Ext N M j) := by
  induction rs generalizing M with
  | nil => simp
  | cons a rs ih =>
    have hann := hmem a List.mem_cons_self
    obtain ⟨ha,hrest⟩ := (isWeaklyRegular_cons_iff _ _ _).mp hreg
    rintro (_ | j) hj
    · have : Subsingleton (N →ₗ[R] M) := by
        refine ⟨fun f g => ?_⟩
        ext x
        apply ha
        change a • f x = a • g x
        rw [← map_smul, ← map_smul, Module.mem_annihilator.mp hann x, map_zero, map_zero]
      exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
    · have : Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop a M)) j) :=
        ih _ (fun b hb => hmem b (List.mem_cons_of_mem _ hb)) hrest j (Nat.lt_of_succ_lt_succ hj)
      let g := AddCommGrpCat.ofHom
        ((Ext.mk₀ (M.smulShortComplex a).f).postcomp N (add_zero (j+1)))
      have : Mono g :=
        (Ext.covariant_sequence_exact₁' N ha.smulShortComplex_shortExact j (j+1) rfl).mono_g
          ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr this).eq_zero_of_src _)
      have hg : g = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator hann (j+1)
      exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ hg)

/-- Weakly regular sequences give depth bounds even for infinite modules. -/
theorem depth_of_regular (I : Ideal R) (M : ModuleCat.{u} R) (rs : List R)
    (hmem : ∀ a ∈ rs, a ∈ I) (hreg : IsWeaklyRegular M rs) :
    (rs.length : ℕ∞) ≤ I.depth M := by
  unfold Ideal.depth
  rw [ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv R (R ⧸ I)) (LinearEquiv.refl R M)]
  apply le_sSup
  intro j hj
  exact ext_vanish _ _ rs (by simpa [ModuleCat.coe_of, Ideal.annihilator_quotient] using hmem)
    hreg j (by simpa using hj)

/-- A convenient version with depth witnessed by explicit sequences in I. -/
theorem acyclic_regular [IsNoetherianRing R]
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (hoff : ExactOff K d I)
    (hreg : ∀ i, ∃ rs : List R, i + 1 ≤ rs.length ∧
      (∀ a ∈ rs, a ∈ I) ∧ IsWeaklyRegular (K i) rs) :
    Conclusion K d I (Bound I) := by
  apply acyclic_depth K d hcomp hbd hoff
  intro i
  obtain ⟨rs,hlen,hmem,hr⟩ := hreg i
  exact le_trans (by exact_mod_cast hlen : ((i+1 : ℕ) : ℕ∞) ≤ rs.length)
    (depth_of_regular I (ModuleCat.of R (K i)) rs hmem hr)

/-- A localized boundary can be cleared by one denominator. -/
lemma clear_boundary (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] T)
    (he : Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g))
    (x : N) (hx : g x = 0) : ∃ s : S, (s : R) • x ∈ LinearMap.range f := by
  obtain ⟨y,hy⟩ := (he (LocalizedModule.mk x 1)).mp
    (by rw [LocalizedModule.map_mk, hx, LocalizedModule.zero_mk])
  induction y using LocalizedModule.induction_on with
  | _ y t =>
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hy
    obtain ⟨s,hs⟩ := hy
    refine ⟨s*t, (s : R) • y, ?_⟩
    simpa [Submonoid.smul_def, mul_smul] using hs

/-- Testing exactness after localization at the primes away from V(I)
suffices to produce the power-annihilation hypotheses of acyclicity. -/
lemma exactOff_of_localized
    (he : ∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P → ∀ i, Function.Exact
      (LocalizedModule.map P.primeCompl (d (i+1))) (LocalizedModule.map P.primeCompl (d i))) :
    ExactOff K d I := by
  intro i x hx a ha
  let J := (LinearMap.range (d (i+1))).colon ({x} : Set (K (i+1)))
  have hj : a ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have hp : P.IsPrime := hP.2
    by_contra h
    obtain ⟨s,hs⟩ := clear_boundary P.primeCompl _ _ (he P (fun hle => h (hle ha)) i) x hx
    exact s.property (hP.1 (Submodule.mem_colon_singleton.mpr hs))
  obtain ⟨k,hk⟩ := hj
  exact ⟨k, Submodule.mem_colon_singleton.mp hk⟩

/-- Local acyclicity with the hypotheses given directly on localizations. -/
theorem acyclic_atPrimes [IsNoetherianRing R]
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (he : ∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P → ∀ i, Function.Exact
      (LocalizedModule.map P.primeCompl (d (i+1))) (LocalizedModule.map P.primeCompl (d i)))
    (hdepth : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → ∀ i,
      ((i+1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P (K i)))) :
    Conclusion K d I (LocalBound I) :=
  acyclic_local K d hcomp hbd (exactOff_of_localized K d he) (fun i P _ hp => hdepth P hp i)

end IsoComm.Acyclic
