import Proof.Action
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# Integral functions on punctured polynomial arcs

Suppose the coefficients of a monic equation are polynomial along an arc.
If `t^d` times a root is polynomial on the punctured arc, the polynomial is
divisible by `X^d`. The argument clears denominators in the monic equation
and specializes at zero, removing one power at each step.
-/

noncomputable section
open Polynomial
namespace IsoComm.Arc

def PolynomialOn (u : ℂˣ → ℂ) : Prop := ∃ P : ℂ[X], ∀ t : ℂˣ, P.eval t.val = u t

namespace PolynomialOn
variable {u v : ℂˣ → ℂ}

theorem const (c : ℂ) : PolynomialOn (fun _ => c) :=
  ⟨C c, fun _ => eval_C⟩

theorem variable_t : PolynomialOn (fun t => t.val) := ⟨X, fun _ => eval_X⟩

theorem add (hu : PolynomialOn u) (hv : PolynomialOn v) :
    PolynomialOn (fun t => u t + v t) := by
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q,hQ⟩ := hv
  exact ⟨P+Q, fun t => by rw [eval_add,hP,hQ]⟩

theorem mul (hu : PolynomialOn u) (hv : PolynomialOn v) :
    PolynomialOn (fun t => u t * v t) := by
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q,hQ⟩ := hv
  exact ⟨P*Q, fun t => by rw [eval_mul,hP,hQ]⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℂˣ → ℂ)
    (h : ∀ i, PolynomialOn (f i)) :
    PolynomialOn (fun t => ∑ i ∈ s, f i t) := by
  choose P hP using h
  exact ⟨∑ i ∈ s, P i, fun t => by simp only [eval_finsetSum, hP]⟩

end PolynomialOn

theorem punctured_ext {P Q : ℂ[X]} (h : ∀ t : ℂˣ, P.eval t.val = Q.eval t.val) :
    P = Q := by
  apply mul_left_cancel₀ X_ne_zero
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_mul,eval_X]
  by_cases ht : t = 0
  · simp [ht]
  · exact congrArg (t * ·) (h (Units.mk0 t ht))

private theorem vanishes (m d : ℕ) (hd : 0 < d)
    (B : ℕ → ℂ[X]) (z : ℂˣ → ℂ)
    (h : ∀ t : ℂˣ, (∑ i ∈ Finset.range m, (B i).eval t.val * z t ^ i) + z t ^ m = 0)
    (Q : ℂ[X]) (hQ : ∀ t : ℂˣ, Q.eval t.val = t.val ^ d * z t) :
    Q.eval 0 = 0 := by
  let R := (∑ i ∈ Finset.range m, B i * (X ^ (d * (m - i)) * Q ^ i)) + Q ^ m
  have he : R = 0 := by
    apply punctured_ext
    intro t
    have e := congrArg (t.val ^ (d*m) * ·) (h t)
    rw [mul_add, mul_zero, Finset.mul_sum] at e
    simp only [R, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_zero, hQ]
    refine Eq.trans ?_ e
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hle := (Finset.mem_range.mp hi).le
      rw [mul_pow, ← pow_mul, ← mul_assoc (t.val ^ _), ← pow_add, ← Nat.mul_add,
        Nat.sub_add_cancel hle, mul_left_comm]
    · rw [mul_pow, pow_mul]
  have h₀ := congrArg (Polynomial.eval 0) he
  simp only [R, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_zero] at h₀
  rw [Finset.sum_eq_zero, zero_add] at h₀
  · exact eq_zero_of_pow_eq_zero h₀
  · intro i hi
    have hp := Nat.mul_pos hd (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))
    rw [zero_pow hp.ne', zero_mul, mul_zero]

theorem no_pole (m : ℕ) (B : ℕ → ℂ[X]) (z : ℂˣ → ℂ)
    (h : ∀ t : ℂˣ, (∑ i ∈ Finset.range m, (B i).eval t.val * z t ^ i) + z t ^ m = 0)
    (d : ℕ) (Q : ℂ[X]) (hQ : ∀ t : ℂˣ, Q.eval t.val = t.val ^ d * z t) :
    X ^ d ∣ Q := by
  induction d generalizing Q with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ d ih =>
    have hd : X ∣ Q := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact vanishes _ _ (Nat.succ_pos d) B z h Q hQ
    obtain ⟨P,rfl⟩ := hd
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply ih
    intro t
    have he := hQ t
    rw [eval_mul, eval_X, pow_succ', mul_assoc] at he
    exact mul_left_cancel₀ t.ne_zero he

variable {n : ℕ}

/-- Applied along any family of evaluations extending the given chart arc. -/
theorem along (γ : ℂˣ → Param n) (hγ : ∀ a : Coord n, PolynomialOn (fun t => a.val (γ t)))
    (ψ : ℂˣ → Norm n →ₐ[ℂ] ℂ)
    (hψ : ∀ t : ℂˣ, ∀ a : Coord n, ψ t (algebraMap (Coord n) (Norm n) a) = a.val (γ t))
    (z : Norm n) (d : ℕ) (Q : ℂ[X])
    (hQ : ∀ t : ℂˣ, Q.eval t.val = t.val ^ d * ψ t z) :
    X ^ d ∣ Q := by
  have hi : IsIntegral (Coord n) z := IsIntegralClosure.isIntegral (A := ↥(Norm n))
    (↥(Coord n)) (Rat n) z
  obtain ⟨P,hP,hz⟩ := hi
  choose B hB using fun i => hγ (P.coeff i)
  apply no_pole P.natDegree B (fun t => ψ t z) _ d Q hQ
  intro t
  let ψ := (ψ t).toRingHom
  let φ := (value (γ t)).toRingHom
  have e : ψ.comp (algebraMap (Coord n) (Norm n)) = φ :=
    RingHom.ext fun a => hψ t a
  have he : Polynomial.eval₂ φ (ψ z) P = 0 := by
    rw [← e, ← Polynomial.eval₂_map, Polynomial.eval₂_hom, Polynomial.eval_map, hz, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree,
    map_one, one_mul] at he
  simp_rw [hB]
  exact he

end IsoComm.Arc
