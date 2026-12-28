import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Leading monomials at a pair of columns

For a polynomial in two vectors of colours, assume order of vanishing at least
k along the diagonal. For a leading exponent of the first column, cut the
colours at c. The order is bounded by the sum of the exponents on the first
column below c and on the second column above c.
-/

noncomputable section

namespace IsoComm.TwoColumn

open MvPolynomial

variable {r : ℕ} {K : Type*} [Field K]

abbrev Pair (r : ℕ) := Fin r ⊕ Fin r
abbrev Poly (r : ℕ) (K : Type*) [CommSemiring K] := MvPolynomial (Pair r) K
abbrev Exp (r : ℕ) := Pair r →₀ ℕ

/-- The first vector is fixed and the second is varied linearly about it. -/
def arc {A : Type*} [CommRing A] (g h : Fin r → A) : Pair r → Polynomial A :=
  Sum.elim (fun a => Polynomial.C (g a))
    (fun a => Polynomial.C (g a) + Polynomial.X * Polynomial.C (h a))

/-- Order of vanishing along the diagonal, tested on constant vectors. -/
def Divisible (k : ℕ) (Q : Poly r K) : Prop :=
  ∀ g h : Fin r → K, Polynomial.X ^ k ∣ aeval (arc g h) Q

variable [Infinite K] {k : ℕ} {Q : Poly r K}

private def genericArc (r : ℕ) (K : Type*) [Field K] : Pair r → Polynomial (Poly r K) :=
  arc (fun a => X (.inl a)) (fun a => X (.inr a))

omit [Infinite K] in
private lemma genericArc_eval (Q : Poly r K) (x : Pair r → K) :
    Polynomial.map (eval x) (aeval (genericArc r K) Q) =
      aeval (arc (fun a => x (.inl a)) (fun a => x (.inr a))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.map_C,
      eval_C, Polynomial.algebraMap_eq]
  | add P Q hP hQ => rw [map_add, Polynomial.map_add, hP, hQ, map_add]
  | mul_X P a hP =>
    rw [map_mul, Polynomial.map_mul, hP, map_mul, aeval_X, aeval_X]
    cases a <;> simp [genericArc, arc]

/-- Polynomial identity over an infinite field upgrades all pointwise tests
to divisibility in the polynomial ring on two universal vectors. -/
lemma Divisible.generic (h : Divisible k Q) :
    Polynomial.X ^ k ∣ aeval (genericArc r K) Q := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← Polynomial.coeff_map, genericArc_eval]
  exact Polynomial.X_pow_dvd_iff.mp (h _ _) d hd

/-- Either vector may itself depend polynomially on the parameter. -/
theorem Divisible.lift (h : Divisible k Q) {A : Type*} [CommRing A] [Algebra K A]
    (g u : Fin r → Polynomial A) :
    Polynomial.X ^ k ∣ aeval (Sum.elim g (fun a => g a + Polynomial.X * u a)) Q := by
  let e := aeval (R := K) (Sum.elim g u)
  let φ := Polynomial.eval₂RingHom e.toRingHom Polynomial.X
  have hX : φ Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _
  have hC (P : Poly r K) : φ (Polynomial.C P) = e P := Polynomial.eval₂_C _ _
  have he (P : Poly r K) : φ (aeval (genericArc r K) P) =
      aeval (Sum.elim g (fun a => g a + Polynomial.X * u a)) P := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, hC, aeval_C, aeval_C]
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
    | mul_X P a hP =>
      rw [map_mul, map_mul, hP, map_mul, aeval_X, aeval_X]
      congr 1
      cases a <;> simp only [genericArc, arc, Sum.elim_inl, Sum.elim_inr, map_add, map_mul,
        hX, hC, e, aeval_X]
  have hg := map_dvd φ h.generic
  rwa [map_pow, hX, he] at hg

section Exponents

variable {σ : Type*}

@[elab_as_elim]
private lemma exp_induct {motive : (σ →₀ ℕ) → Prop} (m : σ →₀ ℕ)
    (zero : motive 0)
    (step : ∀ (m : σ →₀ ℕ) (s : σ), motive m → motive (m + Finsupp.single s 1)) :
    motive m := by
  induction m using Finsupp.induction₂ with
  | zero => exact zero
  | add_single a b m _ _ ih =>
    clear * - step ih
    induction b with
    | zero => simpa using ih
    | succ b hb =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ hb

/-- Assign parameter weight w to the variables. -/
def scale (w : σ → ℕ) :
    MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval (fun a => Polynomial.C (X a) * Polynomial.X ^ w a)

omit [Infinite K] in
lemma scale_monomial (w : σ → ℕ) (m : σ →₀ ℕ) (a : K) :
    scale w (monomial m a) =
      Polynomial.C (monomial m a) * Polynomial.X ^ (Finsupp.weight w m) := by
  induction m using exp_induct with
  | zero =>
    rw [map_zero, pow_zero, mul_one, ← C_apply, scale, aeval_C, Polynomial.algebraMap_apply,
      algebraMap_eq]
  | step m s ih =>
    rw [monomial_add_single, pow_one, map_mul, ih, map_add, Finsupp.weight_single, one_smul,
      pow_add, map_mul, scale, aeval_X]
    ring

omit [Infinite K] in
lemma scale_coefficient (w : σ → ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    ((scale w P).coeff (Finsupp.weight w m)).coeff m = P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, hP, hQ, AddMonoidAlgebra.coeff_add, add_apply]
  | monomial d a =>
    rw [scale_monomial, Polynomial.coeff_C_mul_X_pow]
    split
    · rfl
    · rename_i h
      rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_monomial, ite_eq_right (by rintro rfl; exact h rfl)]

omit [Infinite K] in
lemma order_le_weight (w : σ → ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ)
    (h : Polynomial.X ^ k ∣ scale w P) (hm : P.coeff m ≠ 0) :
    k ≤ Finsupp.weight w m := by
  by_contra! hi
  apply hm
  rw [← scale_coefficient w P m, Polynomial.X_pow_dvd_iff.mp h _ hi, AddMonoidAlgebra.coeff_zero, zero_apply]

end Exponents

/-- A triangular change that may identify some unmarked variables.
All variables retain their colour. -/
structure Change (σ τ : Type*) where
  marked : σ → Bool
  base : σ → σ
  colour : σ → τ
  same : ∀ s, colour (base s) = colour s
  unmarked : ∀ s, marked (base s) = false

namespace Change

variable {σ τ : Type*} (D : Change σ τ)

def head (s : σ) : σ := if D.marked s then s else D.base s

def apply : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun s => if D.marked s then X (D.base s) + X s else X (D.base s))

lemma colour_head (m : σ →₀ ℕ) :
    (m.mapDomain D.head).mapDomain D.colour = m.mapDomain D.colour := by
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext s
  simp only [Function.comp_apply, head]
  split <;> simp [D.same]

lemma marked_head (m : σ →₀ ℕ) (u : σ) (hu : D.marked u) :
    m.mapDomain D.head u = m u := by
  classical
  induction m using exp_induct with
  | zero => simp
  | step m s ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_apply, ih, add_apply]
    have h : u ≠ D.base s := fun e => by simp [e, D.unmarked] at hu
    by_cases hs : D.marked s
    · simp [head, hs]
    · have h' : u ≠ s := by rintro rfl; contradiction
      simp [head, hs, h, h']

omit [Infinite K] in
lemma apply_X (s : σ) : D.apply (X s : MvPolynomial σ K) =
    if D.marked s then X (D.base s) + X s else X (D.base s) := aeval_X _ _

omit [Infinite K] in
private lemma mul_X_support (P : MvPolynomial σ K) (s : σ) (m : σ →₀ ℕ)
    (h : (P * X s).coeff m ≠ 0) :
    ∃ m', m = m' + Finsupp.single s 1 ∧ P.coeff m' ≠ 0 := by
  classical
  rw [coeff_mul_X'] at h
  split at h
  · rename_i hm
    exact ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)))).symm, h⟩
  · contradiction

omit [Infinite K] in
/-- A monomial appearing after substitution preserves total degree per colour
and never gains a marked variable. -/
lemma support (m : σ →₀ ℕ) (a : K) (v : σ →₀ ℕ)
    (h : (D.apply (monomial m a)).coeff v ≠ 0) :
    v.mapDomain D.colour = m.mapDomain D.colour ∧
    ∀ u, D.marked u → v u ≤ m u := by
  classical
  induction m using exp_induct generalizing v with
  | zero =>
    rw [← C_apply, apply, aeval_C, algebraMap_eq, coeff_C] at h
    split at h
    · subst v; simp
    · contradiction
  | step m s ih =>
    rw [monomial_add_single, pow_one, map_mul, D.apply_X] at h
    have step (t : σ) (ht : D.colour t = D.colour s) (hm : D.marked t → t = s)
        (hh : (D.apply (monomial m a) * X t).coeff v ≠ 0) :
        v.mapDomain D.colour = (m + Finsupp.single s 1).mapDomain D.colour ∧
        ∀ u, D.marked u → v u ≤ (m + Finsupp.single s 1 : σ →₀ ℕ) u := by
      obtain ⟨v',rfl,hv⟩ := mul_X_support _ _ _ hh
      obtain ⟨he,hle⟩ := ih _ hv
      refine ⟨by simp [Finsupp.mapDomain_add, he, ht], fun u hu => ?_⟩
      rw [add_apply, add_apply]
      refine add_le_add (hle u hu) ?_
      by_cases ht' : u = t
      · subst u; rw [hm hu]
      · simp [Finsupp.single_apply, ht']
    have base := step (D.base s) (D.same s) (by simp [D.unmarked])
    split at h
    · rw [mul_add, AddMonoidAlgebra.coeff_add, add_apply] at h
      by_cases hb : (D.apply (monomial m a) * X (D.base s)).coeff v = 0
      · apply step s rfl (fun _ => rfl)
        exact fun hs => h (by rw [hb, hs, add_zero])
      · exact base hb
    · exact base h

omit [Infinite K] in
/-- The coefficient at the head exponent is unchanged. -/
lemma coefficient_head (m : σ →₀ ℕ) (a : K) :
    (D.apply (monomial m a)).coeff (m.mapDomain D.head) = a := by
  classical
  induction m using exp_induct with
  | zero =>
    rw [← C_apply, apply, aeval_C, algebraMap_eq, Finsupp.mapDomain_zero, coeff_C,
      ite_eq_left rfl]
  | step m s ih =>
    rw [monomial_add_single, pow_one, map_mul, D.apply_X, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]
    by_cases hs : D.marked s
    · rw [ite_eq_left hs, show D.head s = s from ite_eq_left hs, mul_add,
        AddMonoidAlgebra.coeff_add, add_apply, coeff_mul_X, ih]
      suffices (D.apply (monomial m a) * X (D.base s)).coeff
          (m.mapDomain D.head + Finsupp.single s 1) = 0 by rw [this, zero_add]
      by_contra h
      obtain ⟨n,he,hn⟩ := mul_X_support _ _ _ h
      have hle := (D.support _ _ _ hn).2 s hs
      have hne : s ≠ D.base s := fun e => by
        have := D.unmarked s
        rw [← e, hs] at this
        contradiction
      have he' := DFunLike.congr_fun he s
      simp [D.marked_head m s hs, hne] at he'
      omega
    · rw [ite_eq_right hs, show D.head s = D.base s from ite_eq_right hs, coeff_mul_X, ih]

omit [Infinite K] in
/-- A monomial is isolated when its marked exponents and colour degrees
determine it among all terms of the source polynomial. -/
lemma isolated (P : MvPolynomial σ K) (m : σ →₀ ℕ) (hm : m ∈ P.support)
    (huniq : ∀ n ∈ P.support, m.mapDomain D.colour = n.mapDomain D.colour →
      (∀ s, D.marked s → m s ≤ n s) → n = m) :
    (D.apply P).coeff (m.mapDomain D.head) = P.coeff m := by
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem m hm, D.coefficient_head]
  intro n hn hne
  by_contra h
  obtain ⟨hcol,hmark⟩ := D.support _ _ _ h
  rw [D.colour_head] at hcol
  apply hne
  apply huniq n hn hcol
  intro u hu
  simpa only [D.marked_head m u hu] using hmark u hu

end Change

/-- We mark the first vector below the cut and the second vector above it.
At the cut both entries are identified. -/
def cut (c : Fin r) : Change (Pair r) (Fin r) where
  marked := Sum.elim (fun a => decide (a < c)) (fun a => decide (c < a))
  base := Sum.elim (fun a => if a < c then .inr a else .inl a)
    (fun a => if a < c then .inr a else .inl a)
  colour := Sum.elim id id
  same := by
    rintro (a|a) <;> by_cases h : a < c <;> simp [h]
  unmarked := by
    rintro (a|a) <;> by_cases h : a < c <;> simp [h] <;> exact h.le

def weight (c : Fin r) : Pair r → ℕ :=
  Sum.elim (fun a => if a < c then 1 else 0) (fun a => if c < a then 1 else 0)

lemma cut_weight (m : Exp r) (c : Fin r) :
    Finsupp.weight (weight c) (m.mapDomain (cut c).head) =
      (∑ a : Fin r with a < c, m (.inl a)) + ∑ a : Fin r with c < a, m (.inr a) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type,
    Finset.sum_filter, Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a < c
    · have h' : (cut c).marked (.inl a) := by simp [cut,h]
      simp [weight, h, Change.marked_head _ _ _ h']
    · simp [weight, h]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : c < a
    · have h' : (cut c).marked (.inr a) := by simp [cut,h]
      simp [weight, h, Change.marked_head _ _ _ h']
    · simp [weight, h]

/-- Moving the marked entries gives a one-parameter family based at the
diagonal, with the first vector allowed to vary as well. -/
theorem Divisible.cut (h : Divisible k Q) (c : Fin r) :
    Polynomial.X ^ k ∣ scale (weight c) ((TwoColumn.cut c).apply Q) := by
  let D := TwoColumn.cut c
  let F := (scale (K := K) (weight c)).comp D.apply
  let g (a : Fin r) := F (X (.inl a))
  let u (a : Fin r) : Polynomial (Poly r K) :=
    if a < c then -Polynomial.C (X (.inl a) : Poly r K)
    else if c < a then Polynomial.C (X (.inr a)) else 0
  have hF : F = aeval (R := K) (Sum.elim g (fun a => g a + Polynomial.X * u a)) := by
    apply MvPolynomial.algHom_ext
    rintro (a | a)
    · rw [aeval_X]; rfl
    · rw [aeval_X, Sum.elim_inr]
      simp only [g, F, AlgHom.comp_apply, Change.apply_X]
      rcases lt_trichotomy a c with ha | rfl | ha
      · simp [D, TwoColumn.cut, weight, scale, u, ha, not_lt_of_ge ha.le]
        ring
      · simp [D, TwoColumn.cut, weight, scale, u]
      · simp [D, TwoColumn.cut, weight, scale, u, ha, not_lt_of_ge ha.le]
  change Polynomial.X ^ k ∣ F Q
  rw [hF]
  exact h.lift g u

lemma colour_sum (c : Fin r) (m : Exp r) (a : Fin r) :
    m.mapDomain (cut c).colour a = m (.inl a) + m (.inr a) := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [cut, Finsupp.single_apply]

/-- Leading in lexicographic order on the first vector only. -/
def Leading (Q : Poly r K) (m : Exp r) : Prop :=
  ∀ n ∈ Q.support, ∀ c : Fin r,
    (∀ a < c, n (.inl a) = m (.inl a)) → n (.inl c) ≤ m (.inl c)

omit [Infinite K] in
lemma Leading.isolated {m : Exp r} (h : Leading Q m) (c : Fin r)
    (hdeg : ∀ n ∈ Q.support, (∑ a, n (.inl a)) = ∑ a, m (.inl a))
    (n : Exp r) (hn : n ∈ Q.support)
    (hcol : m.mapDomain (cut c).colour = n.mapDomain (cut c).colour)
    (hmark : ∀ s, (cut c).marked s → m s ≤ n s) : n = m := by
  have hs (a : Fin r) : m (.inl a) + m (.inr a) = n (.inl a) + n (.inr a) := by
    rw [← colour_sum c, ← colour_sum c, hcol]
  have hlo (a : Fin r) : a < c → n (.inl a) = m (.inl a) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      apply le_antisymm (h n hn a (fun b hb => ih b hb (hb.trans ha)))
      exact hmark _ (by simp [cut, ha])
  have hle (a : Fin r) : n (.inl a) ≤ m (.inl a) := by
    rcases lt_trichotomy a c with ha | rfl | ha
    · exact (hlo a ha).le
    · exact h n hn _ hlo
    · have := hmark (.inr a) (by simp [cut,ha])
      have := hs a
      omega
  have he (a : Fin r) : n (.inl a) = m (.inl a) :=
    (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).mp (hdeg n hn) a (Finset.mem_univ _)
  ext (a|a)
  · exact he a
  · have := hs a
    rw [he] at this
    exact (add_left_cancel this).symm

/-- **The two-column bound.** Only constant degree in the first vector is
needed. There is no hypothesis on the degree in the second vector. -/
theorem leading_cut {m : Exp r} (h : Divisible k Q) (hm : m ∈ Q.support)
    (hlead : Leading Q m)
    (hdeg : ∀ n ∈ Q.support, (∑ a, n (.inl a)) = ∑ a, m (.inl a)) (c : Fin r) :
    k ≤ (∑ a : Fin r with a < c, m (.inl a)) + ∑ a : Fin r with c < a, m (.inr a) := by
  rw [← cut_weight]
  apply order_le_weight _ _ _ (h.cut c)
  rw [(cut c).isolated Q m hm (hlead.isolated c hdeg)]
  exact MvPolynomial.mem_support_iff.mp hm

/-- The largest excess of a second-column prefix over the strictly shorter
first-column prefix. -/
def defect (m : Exp r) : ℕ :=
  Finset.univ.sup fun c : Fin r =>
    (∑ a : Fin r with a ≤ c, m (.inr a)) - ∑ a : Fin r with a < c, m (.inl a)

theorem leading_defect {m : Exp r} {d : ℕ} (h : Divisible k Q) (hm : m ∈ Q.support)
    (hlead : Leading Q m)
    (hdeg : ∀ n ∈ Q.support, (∑ a, n (.inl a)) = ∑ a, m (.inl a))
    (hdeg' : (∑ a, m (.inr a)) = d) :
    defect m ≤ d - k := by
  apply Finset.sup_le
  intro c _
  have he := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ≤ c)
    (fun a => m (.inr a))
  simp only [not_le, hdeg'] at he
  have hb := leading_cut h hm hlead hdeg c
  omega

/-- The maximal-cut formulation for columns of fixed bidegree. -/
theorem leading_max {m : Exp r} {d : ℕ} (h : Divisible k Q) (hm : m ∈ Q.support)
    (hlead : Leading Q m)
    (hdeg : ∀ n ∈ Q.support, (∑ a, n (.inl a)) = d)
    (hdeg' : (∑ a, m (.inr a)) = d) :
    k ≤ d - defect m := by
  have hd (n : Exp r) (hn : n ∈ Q.support) : (∑ a, n (.inl a)) = ∑ a, m (.inl a) :=
    (hdeg n hn).trans (hdeg m hm).symm
  have hle := leading_defect h hm hlead hd hdeg'
  suffices k ≤ d by omega
  by_cases hr : r = 0
  · subst r
    have he : scale (K := K) (fun _ : Pair 0 => 0) =
        aeval (Sum.elim (fun _ : Fin 0 => (0 : Polynomial (Poly 0 K)))
          (fun _ : Fin 0 => 0 + Polynomial.X * 0)) := by
      apply MvPolynomial.algHom_ext
      rintro (a | a) <;> exact Fin.elim0 a
    have hp : Polynomial.X ^ k ∣ scale (fun _ => 0) Q := by
      rw [he]
      exact h.lift (fun _ => 0) (fun _ => 0)
    have hz := order_le_weight _ _ _ hp (MvPolynomial.mem_support_iff.mp hm)
    simp [Finsupp.weight_apply] at hz
    omega
  · have : NeZero r := ⟨hr⟩
    have ht := leading_cut h hm hlead hd 0
    have hempty : Finset.univ.filter (fun a : Fin r => a < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a _ => not_lt_of_ge (Fin.zero_le a)
    rw [hempty, Finset.sum_empty, zero_add] at ht
    exact ht.trans (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hdeg'.le)

end IsoComm.TwoColumn
