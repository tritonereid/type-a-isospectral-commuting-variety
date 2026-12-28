import Proof.RowOps

/-!
# Alternation bounds the number of auxiliary rows

A term that is separately linear and alternating in q auxiliary rows vanishes
when q exceeds the number of columns. This follows directly from the exponent
of each row and a transposition fixing any putative surviving monomial.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r q : ℕ}

def rowWeight (i : Fin r) : VarsR n r → ℕ
  | .inl (a,_) => if a = i then 1 else 0
  | .inr _ => 0

lemma weight_sum (i : Fin r) (m : VarsR n r →₀ ℕ) :
    Finsupp.weight (rowWeight i) m = ∑ j, m (.inl (i,j)) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [rowWeight]

lemma double_monomial (i : Fin r) (m : VarsR n r →₀ ℕ) (a : ℂ) :
    subst (double i) (monomial m a) =
      C ((2 : ℂ) ^ Finsupp.weight (rowWeight i) m) * monomial m a := by
  have he : subst (n := n) (double i) = aeval (fun s => C ((2 : ℂ) ^ rowWeight i s) * X s) := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [aeval_X]
    rcases s with ⟨b,j⟩ | z
    · change subst _ (v b j) = C ((2 : ℂ) ^ rowWeight i (.inl (b,j))) * v b j
      by_cases h : b = i <;> simp [h, rowWeight, double, map_ofNat]
    · simp [rowWeight]
  rw [he, aeval_monomial, monomial_eq, Finsupp.weight_eq_sum,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  change C a * _ = _
  simp_rw [mul_comm (m _) (rowWeight i _)]
  rw [mul_left_comm]

lemma double_coeff (i : Fin r) (P : PolyR n r) (m : VarsR n r →₀ ℕ) :
    (subst (double i) P).coeff m =
      (2 : ℂ) ^ Finsupp.weight (rowWeight i) m * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [double_monomial, C_mul_monomial, coeff_monomial, coeff_monomial]
    by_cases h : m = e <;> simp [h]
  | add P Q hP hQ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hP, hQ,
      AddMonoidAlgebra.coeff_add, _root_.add_apply, mul_add]

lemma row_degree {P : PolyR n r} {m : VarsR n r →₀ ℕ} (hm : P.coeff m ≠ 0)
    (i : Fin r) (h : subst (double i) P = P + P) :
    (∑ j, m (.inl (i,j))) = 1 := by
  rw [← weight_sum]
  have e := congrArg (fun Q : PolyR n r => Q.coeff m) h
  rw [double_coeff, AddMonoidAlgebra.coeff_add, _root_.add_apply, ← two_mul] at e
  apply Nat.pow_right_injective (a := 2) le_rfl
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_one] using mul_right_cancel₀ hm e

lemma choose_one {f : Fin n → ℕ} (h : ∑ j, f j = 1) :
    ∃ i : Fin n, ∀ j, f j = if j = i then 1 else 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hle (j : Fin n) (_ : j ∈ Finset.univ) : (if j = i then 1 else 0) ≤ f j := by
    split
    · subst j; exact Nat.one_le_iff_ne_zero.mpr hi
    · exact Nat.zero_le _
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp (by simp [h])
  exact ⟨i, fun j => (he j (Finset.mem_univ _)).symm⟩

def exchangeVar (i k : Fin r) : VarsR n r ≃ VarsR n r :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.swap i k) (Equiv.refl _)) (Equiv.refl _)

theorem exchange_rename (i k : Fin r) :
    subst (n := n) (exchange i k) = rename (exchangeVar i k) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨a,j⟩|z)
  · rw [rename_X]
    exact subst_v _ _ _
  · rw [rename_X]
    exact subst_eig _ _

lemma exchange_fixed (i k : Fin r) (m : VarsR n r →₀ ℕ)
    (he : ∀ j, m (.inl (i,j)) = m (.inl (k,j))) :
    m.mapDomain (exchangeVar i k) = m := by
  ext s
  rw [Finsupp.mapDomain_equiv_apply]
  rcases s with ⟨a,j⟩ | z
  · change m (.inl (Equiv.swap i k a,j)) = _
    by_cases hi : a = i
    · subst a; rw [Equiv.swap_apply_left, he]
    by_cases hk : a = k
    · subst a; rw [Equiv.swap_apply_right, he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hk]
  · rfl

/-- No alternating multilinear polynomial in q vectors of length n survives
if q > n. This remains true with extra variables. -/
theorem alternating_vanish {P : PolyR n r} (u : Fin q → Fin r) (hq : n < q)
    (hlin : ∀ i, subst (double (u i)) P = P + P)
    (halt : ∀ i k, i ≠ k → subst (exchange (u i) (u k)) P = -P) :
    P = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_contra hm
  choose pos hpos using fun i => choose_one (row_degree hm (u i) (hlin i))
  obtain ⟨i,k,hik,he⟩ := Fintype.exists_ne_map_eq_of_card_lt pos (by simpa using hq)
  have hw : ∀ j, m (.inl (u i,j)) = m (.inl (u k,j)) := fun j => by
    rw [hpos i j, hpos k j, he]
  have h := coeff_rename_mapDomain _ (exchangeVar (n := n) (u i) (u k)).injective P m
  rw [exchange_fixed _ _ m hw, ← exchange_rename, halt i k hik, AddMonoidAlgebra.coeff_neg,
    neg_apply] at h
  exact hm (neg_eq_self.mp h)

end IsoComm.Chart.Row
