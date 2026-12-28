import Proof.WalkArc
import Proof.Antisym

/-!
# Extra vanishing for the opposite parity under a transposition

Write any arc colliding at a pair as its symmetric average plus the
parameter times an antisymmetric direction. Treat the direction parameter
as a new indeterminate. Swapping the labels negates that indeterminate,
so the coefficient at the critical degree has to vanish.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {i j : Fin n} {P : PolyR n m}

namespace Parity

variable {A : Type} [CommRing A]

private lemma coeff_neg (p : Polynomial A) (k : ℕ) :
    (Polynomial.aeval (-Polynomial.X : Polynomial A) p).coeff k =
    (-1:A)^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.coeff_add,Polynomial.coeff_add,hp,hq,mul_add]
  | monomial l a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C]
    change (Polynomial.C a * (-Polynomial.X)^l).coeff k = _
    rw [neg_pow,← map_one (Polynomial.C : A →+* Polynomial A),← map_neg,← map_pow,
      ← mul_assoc,← map_mul,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
    split
    · subst l; exact mul_comm _ _
    · rw [mul_zero]

variable [Algebra ℂ A]

private lemma vanish_succ (p : Polynomial A) (hp : Polynomial.X ^ d ∣ p)
    (he : Polynomial.aeval (-Polynomial.X : Polynomial A) p =
      algebraMap ℂ (Polynomial A) ((-1:ℂ)^(d+1)) * p) : Polynomial.X ^ (d+1) ∣ p := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
  · exact Polynomial.X_pow_dvd_iff.mp hp _ h
  have hh := congrArg (fun q : Polynomial A => q.coeff k) he
  rw [coeff_neg,Polynomial.algebraMap_apply,Polynomial.coeff_C_mul,
    map_pow,map_neg,map_one,pow_succ, mul_neg_one,neg_mul] at hh
  have hu : IsUnit (2:A) := by
    simpa only [map_add,map_one,←one_add_one_eq_two] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (algebraMap ℂ A))
  apply (IsUnit.pow k (IsUnit.neg_iff 1 |>.mpr isUnit_one)).mul_left_cancel
  apply hu.mul_left_cancel
  rw [mul_zero,mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp hh

def sw (i j : Fin n) : VarsR n m → VarsR n m := permuteColsVar (Equiv.swap i j)

lemma sw_sw (i j : Fin n) (s : VarsR n m) : sw i j (sw i j s) = s := by
  rcases s with ⟨a,k⟩|k|k <;> simp [sw,permuteColsVar]

lemma collapse_sw (i j : Fin n) (s : VarsR n m) :
    Word.collapse i j (sw i j s) = Word.collapse i j s := by
  have h (k : Fin n) : CRT.merge (i,j) (Equiv.swap i j k) = CRT.merge (i,j) k := by
    by_cases hk : k = i
    · subst k; simp [CRT.merge]
    by_cases hl : k = j
    · subst k; simp [CRT.merge]
    simp [Equiv.swap_apply_def,hk,hl]
  rcases s with ⟨a,k⟩|k|k <;> simp only [sw,permuteColsVar,Word.collapse,h]

lemma collapse_eq (i j : Fin n) (s : VarsR n m) :
    Word.collapse i j s = s ∨ Word.collapse i j s = sw i j s := by
  rcases s with ⟨a,k⟩|k|k <;> by_cases hk : k = j
  all_goals first | subst k; right; simp [Word.collapse,CRT.merge,sw,permuteColsVar,gVar,xVar,yVar]
                  | left; simp [Word.collapse,CRT.merge,hk,gVar,xVar,yVar]



private lemma neg_ray (U D : VarsR n m → A)
    (hu : ∀ s, U (sw i j s) = U s) (hd : ∀ s, D (sw i j s) = -D s)
    (Q : PolyR n m) :
    Polynomial.aeval (-Polynomial.X : Polynomial A) (Row.ray U D Q) =
    Row.ray U D (permuteCols (Equiv.swap i j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C z =>
    rw [Row.ray,aeval_C,Polynomial.algebraMap_apply,Polynomial.aeval_C,
      permuteCols,rename_C,aeval_C]
    rfl
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ s h =>
    rw [map_mul,map_mul,h,map_mul,permuteCols_X,map_mul]
    congr 1
    rw [Row.ray,aeval_X,aeval_X,map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
      Polynomial.aeval_C]
    change Polynomial.C (U s) + -Polynomial.X * Polynomial.C (D s) =
      Polynomial.C (U (sw i j s)) + Polynomial.X * Polynomial.C (D (sw i j s))
    rw [hu,hd,map_neg,mul_neg,neg_mul]

private lemma split_arc (Z : VarsR n m → Polynomial A)
    (hz : ∀ s, (Z s).coeff 0 = (Z (Word.collapse i j s)).coeff 0) :
    ∃ U D : VarsR n m → Polynomial A, (∀ s, U (sw i j s) = U s) ∧
      (∀ s, D (sw i j s) = -D s) ∧ (∀ s, U s + Polynomial.X * D s = Z s) := by
  let k := algebraMap ℂ (Polynomial A) ((2:ℂ)⁻¹)
  have hk : k + k = 1 := by
    rw [show k = _ from rfl,← map_add,show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,map_one]
  let U (s) := k * (Z s + Z (sw i j s))
  have hu (s) : U (sw i j s) = U s := by unfold U; rw [sw_sw,add_comm]
  have hs (s) : Z s - U s = k * (Z s - Z (sw i j s)) := by
    change Z s - k * (Z s + Z (sw i j s)) = _
    conv => lhs; lhs; rw [← one_mul (Z s),← hk]
    ring
  have hv (s) : Polynomial.X ∣ Z s - U s := by
    rw [hs]
    apply dvd_mul_of_dvd_right
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,hz s,hz (sw i j s),collapse_sw,sub_self]
  choose D hD using hv
  refine ⟨U,D,hu,?_,fun s => by rw [←hD,add_sub_cancel]⟩
  intro s
  have he : Polynomial.X * D (sw i j s) = Polynomial.X * -D s := by
    rw [mul_neg,← hD,← hD,hs,hs,sw_sw,← mul_neg,neg_sub]
  ext l
  rw [← Polynomial.coeff_X_mul,he,Polynomial.coeff_X_mul]

end Parity

theorem Order.parity (h : Order i j d P)
    (hs : permuteCols (Equiv.swap i j) P = C ((-1:ℂ)^(d+1)) * P) :
    Order i j (d+1) P := by
  constructor
  intro A _ _ Z hz
  obtain ⟨U,D,hu,hd,he⟩ := Parity.split_arc Z hz
  have hv : Polynomial.X ^ d ∣ Row.ray U D P := by
    apply h.vanish
    intro s
    have hh : U (Word.collapse i j s) = U s := by
      rcases Parity.collapse_eq i j s with e|e
      · rw [e]
      rw [e,hu]
    simp [hh]
  have hs' := Parity.neg_ray U D hu hd P
  rw [hs,map_mul,Row.ray,aeval_C] at hs'
  have hh := Parity.vanish_succ _ hv hs'
  have hg := map_dvd (Polynomial.evalRingHom Polynomial.X) hh
  rw [map_pow] at hg
  change (Polynomial.X : Polynomial (Polynomial A)).eval Polynomial.X ^ (d+1) ∣
    (Row.ray U D P).eval Polynomial.X at hg
  rw [Polynomial.eval_X,Row.eval_ray,funext he] at hg
  exact hg

theorem order_of_pair_parity (h : PairDivisible d P) (hij : i ≠ j)
    (hs : permuteCols (Equiv.swap i j) P = C ((-1:ℂ)^(d+1)) * P) :
    Order i j (d+1) P := (order_of_pair h hij).parity hs

end IsoComm.Chart.Stair
