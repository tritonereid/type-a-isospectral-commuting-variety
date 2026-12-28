import Proof.PinForm

/-!
# Normalizing one chosen row

Column homogeneity makes evaluation with one row fixed to all ones faithful.
The assertion holds for any number of rows, columns, and any uniform degree.
-/

noncomputable section
namespace IsoComm.Chart.Pinned
open Matrix MvPolynomial FischerRows

variable {n r d : ℕ} {P : PolyR n r}

def scale (g : Matrix (Fin r) (Fin n) ℂ) (u : Vec n) : Matrix (Fin r) (Fin n) ℂ :=
  Matrix.of fun a j => u j * g a j

theorem eval_scale (h : SlotDegree d P) (g : Matrix (Fin r) (Fin n) ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (u : Vec n) :
    eval (values (scale g u) z) P = (∏ j, u j ^ d) * eval (values g z) P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [eval_monomial,eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have he (j) : ∑ a, m (.inl (a,j)) = d := by
    rw [← weight_apply,h (mem_support_iff.mp hm)]
  simp only [values,Function.uncurry,Sum.elim_inl,Sum.elim_inr,scale,of_apply,
    mul_pow,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun (a : Fin r) (j : Fin n) => u j ^ m (.inl (a,j)))]
  simp_rw [Finset.prod_pow_eq_pow_sum,he]
  ring

def eig (p : Param n) : Fin n ⊕ Fin n → ℂ := Sum.elim p.2.1 p.2.2

theorem normalized_ext {P Q : PolyR n (r+1)} (c : Fin (r+1))
    (hP : SlotDegree d P) (hQ : SlotDegree d Q)
    (h : ∀ p : Param n, ∀ u : Rows n r,
      eval (values (fill c u) (eig p)) P = eval (values (fill c u) (eig p)) Q) : P = Q := by
  let w (j : Fin n) : PolyR n (r+1) := X (.inl (c,j))
  have hn : (∏ j, w j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _
  apply mul_left_cancel₀ hn
  apply MvPolynomial.funext
  intro v
  let g := Matrix.of fun a j => v (.inl (a,j))
  let p : Param n := (1,fun j => v (.inr (.inl j)),fun j => v (.inr (.inr j)))
  have hv : values g (eig p) = v := by
    funext s; rcases s with ⟨a,j⟩|(i|i) <;> rfl
  rw [map_mul,map_mul,map_prod]
  by_cases hg : ∀ j, g c j ≠ 0
  · congr 1
    let u := fun j => (g c j)⁻¹
    have hu : (∏ j, u j ^ d) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (inv_ne_zero (hg j))
    have he : fill c (fun i => scale g u (c.succAbove i)) = scale g u := by
      ext a j
      by_cases ha : a = c
      · subst a; rw [fill_same]; simp [scale,u,hg]
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
      rw [fill_other]
    apply mul_left_cancel₀ hu
    rw [← hv,← eval_scale hP,← eval_scale hQ]
    exact he ▸ h p (fun i => scale g u (c.succAbove i))
  · push Not at hg
    obtain ⟨j,hj⟩ := hg
    have hz : ∏ i, eval v (w i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [show w j = _ from rfl,eval_X]; exact hj)
    rw [hz,zero_mul,zero_mul]

end IsoComm.Chart.Pinned
