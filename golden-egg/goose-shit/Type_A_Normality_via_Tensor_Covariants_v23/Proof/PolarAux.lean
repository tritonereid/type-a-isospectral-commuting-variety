import Proof.PolarStep

/-!
# Removing rows after polarization

After q polarizations the remaining degree in the original rows is n*d-q.
At q = n*d these rows do not occur, so dropping them and adjoining them
again has no effect. At earlier stages summing the Euler operators in
those rows multiplies the polynomial by a positive integer.
-/

noncomputable section
namespace IsoComm.Chart.PolarStep
open MvPolynomial FischerRows

variable {n r q d : ℕ} {P : PolyR n (r+q)}

def Marked (r q : ℕ) (P : PolyR n (r+q)) : Prop :=
  ∀ i : Fin q, Row.subst (Row.double (Fin.natAdd r i)) P = P + P

lemma blocks_disjoint (i : Fin r) (k : Fin q) : Fin.castAdd q i ≠ Fin.natAdd r k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
  omega

lemma Marked.polar (h : Marked r q P) (i : Fin r) :
    Marked r (q+1) (Row.polar (Fin.castAdd q i) P) := by
  intro k
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.natAdd_last]
    exact Row.polar_last _ _
  | cast k =>
    rw [Fin.natAdd_castSucc,Row.polar_double _ _ (Ne.symm (blocks_disjoint i k)),h k]
    simp only [Row.polar,map_add,Polynomial.coeff_add]
    rfl

lemma old_degree (hw : IsWeightedHomogeneous (columnWeight n (r+q)) P (fun _ => d))
    (h : Marked r q P) {m : VarsR n (r+q) →₀ ℕ} (hm : P.coeff m ≠ 0) :
    (∑ i : Fin r, Finsupp.weight (Row.rowWeight (Fin.castAdd q i)) m) + q = n*d := by
  have he : (∑ i, ∑ j, m (.inl (i,j))) = n*d := by
    rw [Finset.sum_comm]
    simp_rw [← weight_apply]
    rw [hw hm]
    simp
  rw [Fin.sum_univ_add] at he
  have ht (i : Fin q) : (∑ j, m (.inl (Fin.natAdd r i,j))) = 1 :=
    Row.row_degree hm _ (h i)
  simpa only [Row.weight_sum,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] using he

lemma euler_sum (hw : IsWeightedHomogeneous (columnWeight n (r+q)) P (fun _ => d))
    (h : Marked r q P) :
    (∑ i : Fin r, Row.euler (Fin.castAdd q i) P) = ((n*d-q : ℕ) : ℂ) • P := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_sum,Algebra.smul_def,algebraMap_eq,coeff_C_mul]
  simp_rw [Row.euler_coeff]
  rw [← Finset.sum_mul,← Nat.cast_sum]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [← old_degree hw h hm,Nat.add_sub_cancel]

def takeNew (r q : ℕ) (i : Fin (r+q)) (k : Fin q) : ℂ :=
  if i = Fin.natAdd r k then 1 else 0

def putNew (r q : ℕ) (k : Fin q) (i : Fin (r+q)) : ℂ := takeNew r q i k

@[simp] lemma takeNew_old (i : Fin r) (j : Fin n) :
    act (takeNew r q) (Row.v (Fin.castAdd q i) j) = 0 := by
  simp [Row.v,takeNew,blocks_disjoint]

@[simp] lemma takeNew_new (k : Fin q) (j : Fin n) :
    act (takeNew r q) (Row.v (Fin.natAdd r k) j) = Row.v k j := by
  simp [Row.v,takeNew,apply_ite C,ite_mul]

@[simp] lemma putNew_apply (k : Fin q) (j : Fin n) :
    act (putNew r q) (Row.v k j) = Row.v (Fin.natAdd r k) j := by
  simp [Row.v,putNew,takeNew,apply_ite C,ite_mul]

lemma takeNew_linear (h : Marked r q P) :
    IsWeightedHomogeneous (rowWeights n q) (act (takeNew r q) P) (fun _ => 1) := by
  apply (rowWeights_iff _).mpr
  intro i
  have he : (Row.subst (Row.double i)).comp (act (n:=n) (takeNew r q)) =
      (act (takeNew r q)).comp (Row.subst (Row.double (Fin.natAdd r i))) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,j⟩|s)
    · rw [AlgHom.comp_apply,AlgHom.comp_apply]
      change Row.subst (Row.double i) (act (takeNew r q) (Row.v a j)) =
        act (takeNew r q) (Row.subst (Row.double (Fin.natAdd r i)) (Row.v a j))
      cases a using Fin.addCases with
      | left k => simp [Row.double,blocks_disjoint]
      | right k => by_cases hk : k = i <;> simp [Row.double,hk,map_ofNat]
    · simp
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,h i,map_add]

lemma putNew_takeNew (hw : IsWeightedHomogeneous (columnWeight n (r+q)) P (fun _ => d))
    (h : Marked r q P) (hq : q = n*d) :
    act (putNew r q) (act (takeNew r q) P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have ht := old_degree hw h (MvPolynomial.mem_support_iff.mp hm)
  have hz : (∑ i : Fin r, Finsupp.weight (Row.rowWeight (Fin.castAdd q i)) m) = 0 := by
    omega
  have hzero (i : Fin r) (j : Fin n) : m (.inl (Fin.castAdd q i,j)) = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hz i
      (Finset.mem_univ _)
    rw [Row.weight_sum] at hh
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hh j (Finset.mem_univ _)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_mul,map_mul,map_prod,map_prod]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact ((act (putNew r q)).comp (act (n:=n) (takeNew r q))).commutes _
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_pow,map_pow]
  rcases s with ⟨a,j⟩ | s
  · change act (putNew r q) (act (takeNew r q) (Row.v a j)) ^ m (.inl (a,j)) =
      (Row.v a j) ^ m (.inl (a,j))
    cases a using Fin.addCases with
    | left i => rw [hzero,pow_zero,pow_zero]
    | right k => rw [takeNew_new,putNew_apply]
  · rw [act_eig,act_eig]

end IsoComm.Chart.PolarStep
