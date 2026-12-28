import Proof.WalkProject

/-!
# Polynomial moments of a pair row

An Euler derivative acts on each polarized monomial by its exponent.
Repeated derivatives therefore give the required estimates for products
of linear tests, with the second variables left as coefficients.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {i j : Fin n}
variable {S : Finset (Idx n m)} {F : Idx n m → MvPolynomial (Fin n) ℂ}

lemma pderiv_second (v : VarsR n m) (hv : ∀ k, yVar k ≠ v)
    (Q : MvPolynomial (Fin n) ℂ) : pderiv v (rename yVar Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h k => simp only [map_add,h,k,add_zero]
  | mul_X _ k h => rw [map_mul,rename_X,pderiv_mul,h,pderiv_X_of_ne (hv k)]; ring

lemma euler_term (z : Idx n m) (v : VarsR n m) (hv : ∀ k, yVar k ≠ v)
    (Q : MvPolynomial (Fin n) ℂ) :
    X v * pderiv v (rename yVar Q * mon z.2 z.1) =
      C (exps z v : ℂ) * (rename yVar Q * mon z.2 z.1) := by
  rw [← exps_mon z,pderiv_mul,pderiv_second v hv,zero_mul,zero_add,
    mul_left_comm (X v),X_mul_pderiv_monomial,nsmul_eq_mul,map_natCast]
  ring

lemma Order.test (h : Order i j (d+1) (poly S F)) (v : VarsR n m)
    (hv : ∀ k, yVar k ≠ v) (u : ℂ) :
    Order i j d (poly S fun z => C ((exps z v : ℂ) - u) * F z) := by
  have hh := (h.euler v).sub ((h.weaken (Nat.le_succ _)).mul (C u))
  convert hh using 1
  rw [poly,poly,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul,rename_C,euler_term z v hv,map_sub]
  ring

theorem Order.tests {ι : Type} (B : Finset ι) (v : ι → VarsR n m)
    (hv : ∀ b k, yVar k ≠ v b) (u : ι → ℂ) {q : ℕ}
    (h : Order i j d (poly S F)) (hd : q + B.card ≤ d) :
    Order i j q (poly S fun z => (∏ b ∈ B, C ((exps z (v b) : ℂ) - u b)) * F z) := by
  classical
  induction B using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.card_empty] at hd
    simpa using h.weaken hd
  | @insert b B hb ih =>
    rw [Finset.card_insert_of_notMem hb] at hd
    have hh := ih (q:=q+1) (by omega)
    simpa only [Finset.prod_insert hb,mul_assoc] using hh.test (v b) (hv b) (u b)

def testWeight (i : Fin n) (a : Idx n m) (A : Finset ℕ) (T : Finset (Fin m)) (z : Idx n m) :
    MvPolynomial (Fin n) ℂ :=
  (∏ t ∈ T, C ((exps z (gVar t (a.2 t)) : ℂ) - 0)) *
    (∏ b ∈ A, C ((exps z (xVar i) : ℂ) - b))

theorem Order.moment (h : Order i j d (poly S F)) (a : Idx n m)
    (A : Finset ℕ) (T : Finset (Fin m)) {q : ℕ} (hd : A.card + T.card + q ≤ d) :
    (X i - X j)^q ∣ ∑ z ∈ S,
      if fuse i j a = fuse i j z then testWeight i a A T z * F z else 0 := by
  have hh := Order.tests A (fun _ => xVar i) (fun _ _ h => by cases h) Nat.cast
    (q:=q + T.card) h (by omega)
  have ht := Order.tests T (fun t => gVar t (a.2 t)) (fun _ _ h => by cases h) (fun _ => 0)
    (q:=q) hh le_rfl
  simpa only [testWeight,mul_assoc] using ht.coeff a

end IsoComm.Chart.Stair
