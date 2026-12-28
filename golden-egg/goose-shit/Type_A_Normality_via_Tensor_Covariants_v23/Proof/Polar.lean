import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic polarization with vector-valued coefficients

Only finite sums of products of linear forms are used. The target can be an
infinite-dimensional vector space. Extracting the coefficient of the square-free
monomial in independent scalar variables simultaneously polarizes a polynomial
and selects its component of the requested degree. The construction commutes
with linear transformations on either side.
-/

noncomputable section
open Finset
namespace IsoComm.Cov

variable {k E W : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup W] [Module k W]

/-- A finite sum of products of linear forms times constant vectors. -/
inductive Regular (k : Type*) [Field k] {E W : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup W] [Module k W] : (E → W) → Prop
  | term {d : ℕ} (a : Fin d → E →ₗ[k] k) (z : W) :
      Regular k (fun x => (∏ i, a i x) • z)
  | add {f g : E → W} : Regular k f → Regular k g → Regular k (fun x => f x + g x)

theorem dual_ext {x y : W} (h : ∀ l : W →ₗ[k] k, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff k _).mp fun l => by rw [map_sub, h, sub_self]

namespace Regular
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem const (z : W) : Regular k (fun _ : E => z) := by
  simpa using term (Fin.elim0 : Fin 0 → E →ₗ[k] k) z

theorem linear (l : E →ₗ[k] k) : Regular k (fun x => l x) := by
  simpa using term (fun _ : Fin 1 => l) (1 : k)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → E → W) (h : ∀ i ∈ s, Regular k (f i)) :
    Regular k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (k := k) (E := E) (0 : W))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem post {f : E → W} (h : Regular k f) (l : W →ₗ[k] V) :
    Regular k (fun x => l (f x)) := by
  induction h with
  | term a z => simpa only [map_smul] using term a (l z)
  | add _ _ hf hg => simpa only [map_add] using hf.add hg

theorem pre {f : E → W} (h : Regular k f) (l : V →ₗ[k] E) :
    Regular k (fun x => f (l x)) := by
  induction h with
  | term a z => exact term (fun i => (a i).comp l) z
  | add _ _ hf hg => exact hf.add hg

theorem smul {f : E → k} {g : E → W} (h : Regular k f) (hg : Regular k g) :
    Regular k (fun x => f x • g x) := by
  induction h with
  | add _ _ ha hb => simp only [add_smul]; exact ha.add hb
  | @term d a c =>
    induction hg with
    | add _ _ ha hb => simp only [smul_add]; exact ha.add hb
    | @term e b z =>
      have hprod (x : E) :
          (∏ i, Fin.append a b i x) = (∏ i, a i x) * (∏ i, b i x) := by
        simp [Fin.prod_univ_add]
      simpa only [hprod, smul_eq_mul, smul_smul, mul_right_comm _ c] using
        term (Fin.append a b) (c • z)

theorem mul {N : Type*} [CommRing N] [Algebra k N] {f g : E → N}
    (h : Regular k f) (hg : Regular k g) : Regular k (fun x => f x * g x) := by
  induction h with
  | add _ _ ha hb => simp only [add_mul]; exact ha.add hb
  | term a c =>
    induction hg with
    | add _ _ ha hb => simp only [mul_add]; exact ha.add hb
    | term b z =>
      have hprod (x : E) :
          (∏ i, Fin.append a b i x) = (∏ i, a i x) * (∏ i, b i x) := by
        simp [Fin.prod_univ_add]
      simpa only [hprod, smul_mul_smul_comm] using term (Fin.append a b) (c * z)

theorem pow {N : Type*} [CommRing N] [Algebra k N] {f : E → N}
    (h : Regular k f) (d : ℕ) : Regular k (fun x => f x ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact const _
  | succ d ih => simp only [pow_succ]; exact ih.mul h

/-- Scalar components of a polynomial on an affine line are univariate polynomials. -/
theorem on_line {f : E → W} (h : Regular k f) (x y : E) (l : W →ₗ[k] k) :
    ∃ p : Polynomial k, ∀ t : k, p.eval t = l (f (x + t • y)) := by
  induction h with
  | term a z =>
    refine ⟨(∏ i, (Polynomial.C (a i x) + Polynomial.X * Polynomial.C (a i y))) *
      Polynomial.C (l z), fun t => ?_⟩
    simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, map_add, map_smul, smul_eq_mul]
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p + q, fun t => by rw [Polynomial.eval_add, hp, hq, map_add]⟩

end Regular

namespace Polar

variable (k) [Infinite k] (m : ℕ)

private def ev : MvPolynomial (Fin m) k →ₗ[k] (Fin m → k) → k :=
  LinearMap.pi fun x => (MvPolynomial.aeval x).toLinearMap

omit [Infinite k] in
private theorem ev_apply (p : MvPolynomial (Fin m) k) (t : Fin m → k) :
    ev k m p t = MvPolynomial.eval t p := by
  change MvPolynomial.aeval t p = _
  rw [MvPolynomial.aeval_eq_eval]

private theorem ev_inj : LinearMap.ker (ev k m) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro p q h
  apply MvPolynomial.funext
  intro t
  rw [← ev_apply, ← ev_apply, h]

/-- A linear extension of the coefficient functional from polynomial functions
to scalar-valued functions. We only use its values on polynomial functions. -/
def extract : ((Fin m → k) → k) →ₗ[k] k :=
  (MvPolynomial.lcoeff k (∑ i : Fin m, Finsupp.single i 1)).comp
    ((ev k m).exists_leftInverse_of_injective (ev_inj k m)).choose

variable {k m} {d : ℕ}

private theorem multiset_eq_iff (σ : Fin d → Fin m) :
    (∑ i : Fin m, Finsupp.single i (1 : ℕ)) = (∑ i, Finsupp.single (σ i) 1) ↔
    Function.Bijective σ := by
  classical
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card σ).mpr
    have he (i : Fin m) : 1 = ∑ j, if i = σ j then 1 else (0 : ℕ) := by
      simpa [sum_apply, Finsupp.single_apply] using
        DFunLike.congr_fun h i
    constructor
    · intro i
      by_contra! hi
      have h' := he i
      simp [fun j => (hi j).symm] at h'
    · suffices (∑ i : Fin m, (1 : ℕ)) = ∑ _j : Fin d, (1 : ℕ) by
        simpa using this.symm
      calc
        _ = ∑ i : Fin m, ∑ j, if i = σ j then 1 else (0 : ℕ) :=
          sum_congr rfl fun i _ => he i
        _ = _ := by rw [sum_comm]; simp
  · intro h
    exact (Equiv.sum_comp (Equiv.ofBijective σ h) fun i => Finsupp.single i (1 : ℕ)).symm

open scoped Classical in
theorem extract_prod (σ : Fin d → Fin m) :
    extract k m (fun t => ∏ i, t (σ i)) = if Function.Bijective σ then 1 else 0 := by
  let e := ∑ i, Finsupp.single (σ i) (1 : ℕ)
  let p := MvPolynomial.monomial e (1 : k)
  have h : (fun t : Fin m → k => ∏ i, t (σ i)) = ev k m p := by
    funext t
    rw [ev_apply]
    dsimp only [p, e]
    rw [MvPolynomial.monomial_sum_one, map_prod]
    simp [← MvPolynomial.X_pow_eq_monomial]
  have hinv := LinearMap.congr_fun
    ((ev k m).exists_leftInverse_of_injective (ev_inj k m)).choose_spec p
  rw [h, extract, LinearMap.comp_apply, show
      ((ev k m).exists_leftInverse_of_injective (ev_inj k m)).choose (ev k m p) = p from hinv,
    MvPolynomial.lcoeff_apply]
  simp only [p, e, MvPolynomial.coeff_monomial, multiset_eq_iff]



/-- On a pure power of a sum the coefficient counts bijections, hence is nonzero
in characteristic zero. -/
theorem extract_pow_ne_zero [CharZero k] :
    extract k m (fun t => (∑ i, t i) ^ m) ≠ 0 := by
  classical
  have hp : (fun t : Fin m → k => (∑ i, t i) ^ m) =
      ∑ σ : Fin m → Fin m, (fun t => ∏ i, t (σ i)) := by
    funext t
    rw [Finset.sum_apply, ← Fintype.prod_sum (fun _ : Fin m => fun j : Fin m => t j)]
    simp
  rw [hp, map_sum]
  simp_rw [extract_prod]
  rw [sum_boole]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    ⟨id, mem_filter.mpr ⟨mem_univ _, Function.bijective_id⟩⟩).ne'

/-- Characterization of the degree-`m` multilinear form, using the algebraic dual. -/
def Represents (f : E → W) (Q : (Fin m → E) →ₘₗ[k] W) : Prop :=
  ∀ (x : Fin m → E) (l : W →ₗ[k] k),
    l (Q x) = extract k m (fun t => l (f (∑ i, t i • x i)))

/-- Symmetric multilinear representative of each homogeneous component. -/
theorem exists_form (m : ℕ) {f : E → W} (h : Regular k f) :
    ∃ Q : (Fin m → E) →ₘₗ[k] W, Represents f Q := by
  classical
  induction h with
  | add hf hg ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    refine ⟨P + Q, fun x l => ?_⟩
    rw [add_apply, map_add, hP, hQ, ← map_add]
    congr 1
    funext t
    exact (map_add _ _ _).symm
  | @term d a z =>
    let T (σ : Fin d → Fin m) : (Fin m → E) →ₘₗ[k] W :=
      if h : Function.Bijective σ then
        (MultilinearMap.mkPiRing k (Fin m) z).compLinearMap
          (fun j => a ((Equiv.ofBijective σ h).symm j))
      else 0
    refine ⟨∑ σ, T σ, fun x l => ?_⟩
    let c (σ : Fin d → Fin m) := (∏ i, a i (x (σ i))) * l z
    have hexp : (fun t : Fin m → k => l ((∏ i, a i (∑ j, t j • x j)) • z)) =
        ∑ σ : Fin d → Fin m, c σ • (fun t => ∏ i, t (σ i)) := by
      funext t
      simp only [map_smul, map_sum, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      rw [Fintype.prod_sum, sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [prod_mul_distrib, mul_assoc, mul_comm]
    rw [hexp, map_sum, sum_apply, map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_smul, extract_prod]
    by_cases hσ : Function.Bijective σ
    · let e := Equiv.ofBijective σ hσ
      have he : (∏ i, a (e.symm i) (x i)) = ∏ i, a i (x (σ i)) := by
        rw [← Equiv.prod_comp e]
        simp [e]
      simp only [T, dite_eq_left hσ, ite_eq_left hσ, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiRing_apply, map_smul, smul_eq_mul, mul_one]
      exact congrArg (· * l z) he
    · simp only [T, dite_eq_right hσ, ite_eq_right hσ, zero_apply, map_zero, smul_zero]

/-- A transformation law for the diagonal polynomial gives the same law on the
polarization, in any tensor degree. -/
theorem Represents.natural {f : E → W} {Q : (Fin m → E) →ₘₗ[k] W}
    (h : Represents f Q) (a : E →ₗ[k] E) (b : W →ₗ[k] W)
    (hab : ∀ y, f (a y) = b (f y)) (x : Fin m → E) :
    Q (fun j => a (x j)) = b (Q x) := by
  refine dual_ext (k := k) fun l => ?_
  rw [h]
  change _ = (l.comp b) (Q x)
  rw [h]
  congr 1
  funext t
  simp only [LinearMap.comp_apply, ← hab, map_sum, map_smul]

/-- The coefficient of a homogeneous pure power on a line. -/
theorem Represents.diag {f : E → W} {Q : (Fin m → E) →ₘₗ[k] W}
    (h : Represents f Q) {x : E} {z : W} (hx : ∀ c : k, f (c • x) = c ^ m • z) :
    Q (fun _ => x) = extract k m (fun t => (∑ i, t i) ^ m) • z := by
  refine dual_ext (k := k) fun l => ?_
  rw [h, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1
  funext t
  rw [← sum_smul, hx, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

end Polar
end IsoComm.Cov
