import Proof.RowPolar

/-!
# Two evaluations of a polarization

Substituting the old row A into its polarization gives the Euler operator.
If the polynomial vanishes when a linear auxiliary slot equals A, exchanging
this slot with the polarizing direction before substitution gives minus the
original polynomial.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial

variable {n r s : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem monomial_add {σ : Type*} [Fintype σ] (m : σ →₀ ℕ) (c : ℂ)
    (z : σ) (hz : m z = 1) (t : A) (f g h : σ → A)
    (hon : f z = g z + t * h z)
    (hoff : ∀ u, u ≠ z → m u ≠ 0 → f u = g u ∧ h u = g u) :
    aeval f (monomial m c) = aeval g (monomial m c) + t * aeval h (monomial m c) := by
  classical
  let R (p : σ → A) := ∏ u ∈ Finset.univ.erase z, p u ^ m u
  have he (p : σ → A) : aeval p (monomial m c) = algebraMap ℂ A c * (p z * R p) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z), hz, pow_one]
  have he' (p : σ → A) (hp : ∀ u, u ≠ z → m u ≠ 0 → p u = g u) : R p = R g := by
    apply Finset.prod_congr rfl
    intro u hu
    by_cases h : m u = 0
    · rw [h, pow_zero, pow_zero]
    · rw [hp u (Finset.mem_erase.mp hu).1 h]
  rw [he f, he g, he h, he' f (fun u hu hm => (hoff u hu hm).1),
    he' h (fun u hu hm => (hoff u hu hm).2), hon]
  ring

lemma eval_row_linear (P : PolyR n r) (i : Fin r) (hl : subst (double i) P = P + P)
    (t : A) (f g h : VarsR n r → A)
    (hon : ∀ j, f (.inl (i,j)) = g (.inl (i,j)) + t * h (.inl (i,j)))
    (hoff : ∀ u, (∀ j, u ≠ .inl (i,j)) → f u = g u ∧ h u = g u) :
    aeval f P = aeval g P + t * aeval h P := by
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j,hj⟩ := choose_one (row_degree (MvPolynomial.mem_support_iff.mp hm) i hl)
  refine monomial_add m _ (.inl (i,j)) (by simp [hj]) t f g h (hon j) ?_
  intro u hu hum
  apply hoff
  rintro k rfl
  have hkj : k ≠ j := fun he => hu (by rw [he])
  exact hum (by rw [hj, ite_eq_right hkj])

/-- Identify row i with row a, leaving all other rows in place. -/
def same (a i : Fin r) : Rows n r r := fun k j => if k = i then v a j else v k j

/-- Substitute row a for a final slot and discard the final variable. -/
def close (a : Fin r) : Rows n (r+1) r :=
  Fin.lastCases (motive := fun _ => Fin n → PolyR n r) (v a) v

@[simp] lemma close_last (a : Fin r) (j : Fin n) : close a (Fin.last r) j = v a j := by
  rw [close, Fin.lastCases_last]

@[simp] lemma close_cast (a i : Fin r) (j : Fin n) : close a i.castSucc j = v i j := by
  rw [close, Fin.lastCases_castSucc]

theorem path_zero (a : Fin r) (z : Fin n → PolyR n r) (P : PolyR n r) :
    (aeval (path a v z) P).coeff 0 = P := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.eval_C]
  | add _ _ hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X P s hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X]
    rcases s with ⟨i,j⟩|s
    · by_cases h : i = a <;> simp [path, h, v]
    · simp [path]

/-- Differentiate the identity P(A,…,A,…) = 0, with A occurring in
a second slot which is separately linear. -/
theorem path_cycle (a i : Fin r) (hi : i ≠ a) (P : PolyR n r)
    (hl : subst (double i) P = P + P) (hc : subst (same a i) P = 0) :
    (aeval (path a (same a i) (v i)) P).coeff 1 = -P := by
  let f := path a (v : Rows n r r) (v i)
  let g := path a (same (n := n) a i) (v i)
  let h (s : VarsR n r) := aeval f (subst (same a i) (X s))
  have hh : aeval h P = 0 := by
    have he : aeval (R := ℂ) h = (aeval f).comp (subst (same a i)) := by
      apply MvPolynomial.algHom_ext
      intro s
      rw [aeval_X]
      rfl
    rw [he, AlgHom.comp_apply, hc, map_zero]
  have he : aeval h P = aeval g P + Polynomial.X * aeval f P := by
    apply eval_row_linear _ _ hl
    · intro j
      change aeval f (subst (same a i) (v i j)) = _
      rw [subst_v]
      simp [same, v, f, g, path, hi]
    · rintro (⟨k,j⟩ | z) hu
      · have hk : k ≠ i := fun e => hu j (by rw [e])
        change aeval f (subst (same a i) (v k j)) = _ ∧ _
        rw [subst_v]
        simp [same, v, f, g, path, hk]
      · simp [h, f, g, path]
  have h1 := congrArg (fun R : Polynomial (PolyR n r) => R.coeff 1) (he.symm.trans hh)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul _ 0, path_zero, Polynomial.coeff_zero] at h1
  exact eq_neg_iff_add_eq_zero.mpr h1

theorem close_swap_polar (a i : Fin r) (hi : i ≠ a) (P : PolyR n r)
    (hl : subst (double i) P = P + P) (hc : subst (same a i) P = 0) :
    subst (close a) (subst (exchange i.castSucc (Fin.last r)) (polar a P)) = -P := by
  let f (k : Fin (r+1)) (j : Fin n) :=
    subst (close a) (exchange i.castSucc (Fin.last r) k j)
  have hf : (fun k : Fin r => f k.castSucc) = same a i := by
    funext k j
    by_cases h : k = i <;> simp [f, exchange, same, Equiv.swap_apply_def, h, Fin.castSucc_ne_last]
  have hg : f (Fin.last r) = v i := by
    funext j
    simp [f, exchange]
  rw [← AlgHom.comp_apply, subst_comp]
  change subst f (polar a P) = _
  rw [subst_polar, hf, hg, path_cycle a i hi P hl hc]

end IsoComm.Chart.Row
