import Proof.DetCriterion
import Mathlib.LinearAlgebra.Matrix.Block

/-! Vandermonde denominators on the locus of distinct second coordinates. -/
noncomputable section
open Matrix MvPolynomial
namespace IsoComm.Chart
variable {n r : ℕ}

def discr {A : Type*} [CommRing A] (z : Fin n → A) : A :=
  ∏ i, ∏ j ∈ Finset.Iio i, (z i - z j)

def discPoly (n r : ℕ) : PolyR n r := discr fun i => X (.inr (.inr i))
def discCoord (n : ℕ) : Coord n := discr eigB

lemma disc_eval (p : Param n) :
    eval (sample p) (discPoly n n) = value p (discCoord n) := by
  simp only [discPoly, discCoord, discr, map_prod, map_sub, eval_X]
  rfl

lemma disc_ne (n : ℕ) : discCoord n ≠ 0 := by
  let p : Param n := (1,0,fun j => (j.val : ℂ))
  intro hd
  have h := congrArg (value p) hd
  rw [map_zero] at h
  apply (show value p (discCoord n) ≠ 0 from ?_) h
  simp only [discCoord, discr, map_prod, map_sub]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  change (i.val : ℂ) ≠ j.val
  exact (Nat.cast_injective (R := ℂ)).ne (ne_of_gt (Finset.mem_Iio.mp hj : j < i))

def triangular (f : Fin n → Fin r) : Matrix (Fin n) (Fin n) (PolyR n r) :=
  Matrix.of fun i j => X (.inl (f i,j)) *
    ∏ k ∈ Finset.Iio i, (X (.inr (.inr j)) - X (.inr (.inr k)))

lemma triangular_det (f : Fin n → Fin r) :
    (triangular f).det = (∏ i, X (.inl (f i,i))) * discPoly n r := by
  have h : (triangular f).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    unfold triangular
    rw [Matrix.of_apply, Finset.prod_eq_zero (Finset.mem_Iio.mpr hj) (sub_self _), mul_zero]
  rw [det_of_isUpperTriangular h]
  simp only [triangular, Matrix.of_apply, discPoly, discr, Finset.prod_mul_distrib]

lemma triangular_generated (f : Fin n → Fin r) :
    Generated 1 ((∏ i, X (.inl (f i,i))) * discPoly n r) := by
  rw [← triangular_det]
  let I (i : Fin n) := ↥(Finset.Iio i).powerset
  let a (i : Fin n) (k : I i) := (Finset.Iio i \ k.val).card
  let c (i : Fin n) (k : I i) : PolyR n r :=
    (-1) ^ k.val.card * ∏ s ∈ k.val, X (.inr (.inr s))
  have hc (i : Fin n) (k : I i) : Generated 0 (c i k) := by
    exact (Generated.pow_zero _ Generated.one.neg).mul (Generated.prod_zero fun s _ => Generated.varY s)
  convert Generated.det_sum (fun i (_ : I i) => f i) (fun _ _ => 0) a c hc using 2
  refine Matrix.ext fun i j => ?_
  simp only [triangular, Matrix.of_apply, Finset.prod_sub, Finset.prod_const, Finset.mul_sum,
    c, a, pow_zero, mul_one]
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


def columnMon (m : Fin n → Fin r → ℕ) : PolyR n r :=
  ∏ j, ∏ i, (X (.inl (i,j)) : PolyR n r) ^ m j i

lemma columnMon_generated {d : ℕ} (m : Fin n → Fin r → ℕ)
    (h : ∀ j, ∑ i, m j i = d) :
    Generated d (columnMon m * discPoly n r ^ d) := by
  induction d generalizing m with
  | zero =>
    have hz (j : Fin n) (i : Fin r) : m j i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp (h j) i (Finset.mem_univ _)
    simpa [columnMon, hz] using (Generated.one (n := n) (r := r))
  | succ d ih =>
    have hx (j : Fin n) : ∃ i : Fin r, 0 < m j i := by
      by_contra! he
      have hh := h j
      rw [Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (he i))] at hh
      omega
    choose f hf using hx
    let m' := fun (j : Fin n) (i : Fin r) => m j i - if i = f j then 1 else 0
    have he (j : Fin n) (i : Fin r) :
        m j i = m' j i + (if i = f j then 1 else 0) := by
      unfold m'
      split_ifs with h
      · subst i
        exact (Nat.sub_add_cancel (hf j)).symm
      · simp
    have h' (j : Fin n) : ∑ i, m' j i = d := by
      have ht := h j
      simp_rw [he j, Finset.sum_add_distrib] at ht
      simpa using ht
    have hm : columnMon m = columnMon m' * ∏ j, X (.inl (f j,j)) := by
      unfold columnMon
      simp_rw [he, pow_add, Finset.prod_mul_distrib]
      simp
    rw [hm,pow_succ,mul_mul_mul_comm]
    exact (ih m' h').mul (triangular_generated f)

theorem generated_after_discr {d : ℕ} {Q : PolyR n r}
    (h : IsWeightedHomogeneous (columnWeight n r) Q (fun _ => d)) :
    Generated d (Q * discPoly n r ^ d) := by
  rw [Q.as_sum, Finset.sum_mul]
  apply Generated.sum
  intro m hm
  let k := fun (j : Fin n) (i : Fin r) => m (.inl (i,j))
  have hk (j : Fin n) : ∑ i, k j i = d := by
    have e := congrFun (h (mem_support_iff.mp hm)) j
    rw [weight_apply] at e
    exact e
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sum_type, Finset.prod_comm,
    mul_assoc, mul_right_comm _ (_ * _) (discPoly n r ^ d), ← mul_assoc]
  have hh : Generated d (C (Q.coeff m) * (columnMon k * discPoly n r ^ d)) := by simpa using (Generated.const (Q.coeff m)).mul (columnMon_generated k hk)
  exact hh.mul
    ((Generated.prod_zero fun i _ => (Generated.varX i).pow_zero _).mul
      (Generated.prod_zero fun i _ => (Generated.varY i).pow_zero _))

theorem integral_discr (z : Norm n) :
    ∃ d : ℕ, ∃ a : Coord n,
      algebraMap (Coord n) (Norm n) (discCoord n ^ d) * z = algebraMap (Coord n) (Norm n) a := by
  obtain ⟨d,Q,hQ,hw⟩ := exists_cleared z
  let w := algebraMap (Coord n) (Norm n) (discCoord n ^ d) * z
  have hw' : Cleared w d (Q * discPoly n n ^ d) := by
    intro p
    unfold w
    rw [map_mul,map_pow,disc_eval,hQ,map_mul,chartValue_base]
    change _ = _ * (value p (discCoord n ^ d) * _)
    rw [map_pow,mul_comm (value p (discCoord n) ^ d),mul_assoc]
  obtain ⟨a,ha⟩ := descend_of_generated hw' (generated_after_discr hw)
  exact ⟨d,a,ha.symm⟩

end IsoComm.Chart
