import Proof.Fischer
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Vanishing on a two-by-two determinantal locus

The proof only uses polynomial division by a linear relation after clearing a
power of its leading coefficient. Cancellation of that coefficient gives a
polynomial quotient.
-/

noncomputable section
namespace IsoComm.Three

open MvPolynomial Fischer

variable {σ : Type*} [DecidableEq σ]

theorem linear_remainder (a i : σ) (b P : Pol σ) :
    ∃ (k : ℕ) (Q : Pol σ), (X a * X i - b) ∣ X a ^ k * P - Q ∧
    ∀ v : σ → ℂ, v a ≠ 0 →
      eval v Q = v a ^ k * eval (Function.update v i (eval v b / v a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp,fun _ _ => by simp⟩
  | add P R h k =>
    obtain ⟨m,Q,hQ,eQ⟩ := h
    obtain ⟨l,S,hS,eS⟩ := k
    refine ⟨m+l, X a ^ l * Q + X a ^ m * S, ?_, fun v hv => ?_⟩
    · convert dvd_add (dvd_mul_of_dvd_right hQ (X a ^ l))
        (dvd_mul_of_dvd_right hS (X a ^ m)) using 1
      rw [pow_add]
      ring
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,eval_X,eQ v hv,eS v hv,map_add,pow_add]
      ring
  | mul_X P j h =>
    obtain ⟨m,Q,hQ,eQ⟩ := h
    by_cases hj : j = i
    · subst j
      refine ⟨m+1, Q * b, ?_, fun v hv => ?_⟩
      · convert dvd_add (dvd_mul_of_dvd_left hQ b)
          (dvd_mul_left (X a * X i - b) (X a ^ m * P)) using 1
        rw [pow_succ]; ring
      · rw [map_mul,eQ v hv,map_mul,eval_X,Function.update_self,pow_succ]
        field_simp
    · refine ⟨m, Q * X j, ?_, fun v hv => ?_⟩
      · rw [← mul_assoc, ← sub_mul]
        exact dvd_mul_of_dvd_left hQ _
      · rw [map_mul,eQ v hv,map_mul,eval_X,eval_X,Function.update_of_ne hj,mul_assoc]

theorem linear_dvd_of_update_zero (a i : σ) (b P : Pol σ)
    (hb : ¬ X a ∣ b)
    (h : ∀ v : σ → ℂ, v a ≠ 0 → eval (Function.update v i (eval v b / v a)) P = 0) :
    (X a * X i - b) ∣ P := by
  obtain ⟨k,Q,hQ,eQ⟩ := linear_remainder a i b P
  have hz : X a * Q = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul,eval_X,map_zero]
    by_cases hv : v a = 0
    · rw [hv,zero_mul]
    · rw [eQ v hv,h v hv,mul_zero,mul_zero]
  have hQ0 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero a)
  rw [hQ0,sub_zero] at hQ
  have hn : ¬ X a ∣ X a * X i - b := by
    intro he
    exact hb (by simpa using dvd_sub (dvd_mul_right (X a) (X i)) he)
  clear eQ hQ0 hz
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [pow_succ', mul_assoc, dvd_X_mul_iff] at hQ
    exact ih (hQ.resolve_right fun h' => hn h'.1)

/-- Every polynomial vanishing whenever the four specified entries have
zero minor is a polynomial multiple of that minor. -/
theorem minor_dvd {a b c e : σ} (hab : a ≠ b) (hac : a ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (P : Pol σ)
    (h : ∀ v : σ → ℂ, v a ≠ 0 → v a * v e = v b * v c → eval v P = 0) :
    (X a * X e - X b * X c) ∣ P := by
  apply linear_dvd_of_update_zero
  · simp [X_dvd_mul_iff, hab, hac]
  · intro v hv
    apply h
    · rwa [Function.update_of_ne hea.symm]
    · rw [Function.update_of_ne hea.symm,Function.update_self,Function.update_of_ne heb.symm,
        Function.update_of_ne hec.symm,map_mul,eval_X,eval_X,mul_div_cancel₀ _ hv]

end IsoComm.Three
