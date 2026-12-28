import Proof.V19DepthDen

/-!
# Alternating trace on an ordered chart

The signed orbit sum of each polynomial is a polynomial alternant. On
the chart we divide it by a single nonzero Plücker coordinate. The result
is a regular section of the invariant ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open Cx Coloring Equiv MvPolynomial
variable {n m : ℕ} {S : Finset (Fin (count n m))}

def antisym (p : R n m) : R n m :=
  ∑ σ : Orderings m, (Perm.sign σ : ℤ) * qPoly σ p

def monomial (n : ℕ) (a b : Fin m → ℕ) : R n m :=
  ∏ i, px n i ^ a i * py n i ^ b i

lemma antisym_monomial (n : ℕ) (a b : Fin m → ℕ) :
    antisym (monomial n a b) = Alternant.det (px n) (py n) a b := by
  rw [Alternant.det,← Matrix.det_transpose,Matrix.det_apply']
  simp [antisym,monomial]

lemma monomial_mem (n : ℕ) (a b : Fin m → ℕ) :
    antisym (monomial n a b) ∈ altIdeal n m := by
  rw [antisym_monomial]
  have he : altIdeal n m = Alternant.alt (px n) (py n) := by
    unfold altIdeal Alternant.alt
    congr 2
    exact funext (delta_minor n)
  rw [he]
  exact Alternant.det_mem _ _ _ _

lemma mono_px (n : ℕ) (a b : Fin m → ℕ) (k : Fin m) :
    px n k * monomial n a b = monomial n (a + Pi.single k 1) b := by
  simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single k (f:=fun i => px n i ^ (Pi.single k 1 : Fin m → ℕ) i)
    (fun i _ hi => by simp [hi]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [Pi.single_eq_same,pow_one,mul_assoc,mul_comm]

lemma mono_py (n : ℕ) (a b : Fin m → ℕ) (k : Fin m) :
    py n k * monomial n a b = monomial n a (b + Pi.single k 1) := by
  simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single k (f:=fun i => py n i ^ (Pi.single k 1 : Fin m → ℕ) i)
    (fun i _ hi => by simp [hi]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [Pi.single_eq_same,pow_one,mul_left_comm,mul_comm]

lemma antisym_mul (p q : R n m) (hp : ∀ σ : Orderings m, qPoly σ p = p) :
    antisym (p*q) = p * antisym q := by
  simp only [antisym,map_mul,hp,Finset.mul_sum,mul_left_comm p]

theorem antisym_mem (p : R n m) : antisym p ∈ altIdeal n m := by
  suffices h : ∀ a b : Fin m → ℕ, antisym (p * monomial n a b) ∈ altIdeal n m by
    simpa [monomial] using h 0 0
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro a b
    rw [antisym_mul (C c) _ (fun σ => (qPoly σ).commutes c)]
    exact Ideal.mul_mem_left _ _ (monomial_mem _ _ _)
  | add p q hp hq =>
    intro a b
    rw [add_mul]
    have he (r s : R n m) : antisym (r+s) = antisym r + antisym s := by
      simp [antisym,mul_add,Finset.sum_add_distrib]
    rw [he]
    exact add_mem (hp a b) (hq a b)
  | mul_X p l hp =>
    intro a b
    rcases l with (i|i)|(k|k)
    · change antisym (p * zx m i * _) ∈ _
      rw [mul_comm p,mul_assoc,antisym_mul _ _ (fun σ => q_zx σ i)]
      exact Ideal.mul_mem_left _ _ (hp a b)
    · change antisym (p * zy m i * _) ∈ _
      rw [mul_comm p,mul_assoc,antisym_mul _ _ (fun σ => q_zy σ i)]
      exact Ideal.mul_mem_left _ _ (hp a b)
    · change antisym (p * px n k * _) ∈ _
      rw [mul_assoc,mono_px]
      exact hp _ _
    · change antisym (p * py n k * _) ∈ _
      rw [mul_assoc,mono_py]
      exact hp _ _

end IsoComm.V19.Hilb.Procesi
