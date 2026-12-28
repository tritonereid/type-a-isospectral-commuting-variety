import Proof.ThreeRows

/-!
# Extracting a highest-weight representative

Among nonzero residuals choose one minimizing first the largest weight of a
monomial, then the size of its support. Elementary row additions and row
doublings show that it is fixed by the triangular unipotent transformations
and homogeneous in each row.
-/

noncomputable section
namespace IsoComm.Three
open Chart MvPolynomial

def height : VarsR 3 3 → ℕ
  | .inl (i,_) => i.val
  | .inr _ => 0

def top (P : H) := P.support.sup (Finsupp.weight height)

structure Highest (d : ℕ) (P : H) extends Residual d P where
  ne : P ≠ 0
  min : ∀ Q, Q ≠ 0 → Residual d Q → top P ≤ top Q
  small : ∀ Q, Q ≠ 0 → Residual d Q → top Q ≤ top P → P.support.card ≤ Q.support.card

variable {d : ℕ} {P Q : H}

theorem highest_exists (h : ∃ P, P ≠ 0 ∧ Residual d P) : ∃ P, Highest d P := by
  classical
  have hex : ∃ n, ∃ P, P ≠ 0 ∧ Residual d P ∧ top P = n := by
    obtain ⟨P,hP,h⟩ := h
    exact ⟨_,P,hP,h,rfl⟩
  have hs : ∃ k, ∃ P, P ≠ 0 ∧ Residual d P ∧ top P = Nat.find hex ∧ P.support.card = k := by
    obtain ⟨P,hP,h,hk⟩ := Nat.find_spec hex
    exact ⟨_,P,hP,h,hk,rfl⟩
  obtain ⟨P,hP,h,ht,hk⟩ := Nat.find_spec hs
  refine ⟨P,h,hP,?_,?_⟩
  · intro Q hQ hr
    rw [ht]
    exact Nat.find_min' hex ⟨Q,hQ,hr,rfl⟩
  · intro Q hQ hr he
    rw [hk]
    exact Nat.find_min' hs ⟨Q,hQ,hr,le_antisymm (he.trans_eq ht)
      (Nat.find_min' hex ⟨Q,hQ,hr,rfl⟩),rfl⟩

def shearMatrix (i k : Fin 3) (c : ℂ) : Mat :=
  fun a b => (if a = b then 1 else 0) + if a = i ∧ k = b then c else 0

def shear (i k : Fin 3) (c : ℂ) : H →ₐ[ℂ] H := act (shearMatrix i k c)

@[simp] theorem shear_entry (i k : Fin 3) (c : ℂ) (a j : Fin 3) :
    shear i k c (X (.inl (a,j))) =
      X (.inl (a,j)) + if a = i then C c * X (.inl (k,j)) else 0 := by
  rw [shear,act_entry]
  by_cases ha : a = i <;>
    simp [shearMatrix,ha,apply_ite C,add_mul,ite_mul,Finset.sum_add_distrib]

@[simp] theorem shear_eig (i k : Fin 3) (c : ℂ) (s : Fin 3 ⊕ Fin 3) :
    shear i k c (X (.inr s)) = X (.inr s) := act_eig _ _

theorem Highest.shear (h : Highest d P) (i k : Fin 3) (hk : k < i) (c : ℂ) :
    Three.shear i k c P = P := by
  have hsub (s : VarsR 3 3) :
      Below height (height s) (Three.shear i k c (X s) - X s) := by
    rcases s with ⟨a,j⟩ | s
    · rw [shear_entry,add_sub_cancel_left]
      by_cases ha : a = i
      · subst a; rw [ite_eq_left rfl]
        have hg := (isWeightedHomogeneous_C height c).mul
          (isWeightedHomogeneous_X ℂ height (.inl (k,j)))
        rw [zero_add] at hg
        intro m hm
        rw [hg hm]
        exact hk
      · rw [ite_eq_right ha]; exact .zero _ _
    · rw [shear_eig,sub_self]; exact .zero _ _
  have hb : Below height (top P) (Three.shear i k c P - P) :=
    below_subst _ hsub (fun _ hm => Finset.le_sup hm)
  apply sub_eq_zero.mp
  by_contra hn
  have he := h.min _ hn ((h.toResidual.act (shearMatrix i k c)).sub h.toResidual)
  obtain ⟨m,hm,he'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hn)
    (Finsupp.weight height)
  exact (hb m (mem_support_iff.mp hm)).not_ge (he.trans_eq he')

def doubleMatrix (i : Fin 3) : Mat :=
  fun a b => if a = b then (if a = i then 2 else 1) else 0

theorem double_act (i : Fin 3) : act (doubleMatrix i) = Row.subst (Row.double i) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨a,j⟩|s)
  · rw [act_entry]
    change _ = Row.subst _ (Row.v a j)
    rw [Row.subst_v]
    by_cases ha : a = i <;>
      simp [doubleMatrix,ha,apply_ite C,ite_mul,Row.double,Row.v,map_ofNat]
  · rw [act_eig,Row.subst_eig]

theorem Highest.row_homogeneous (h : Highest d P) (i : Fin 3) :
    ∃ m : ℕ, IsWeightedHomogeneous (Row.rowWeight i) P m := by
  obtain ⟨v,hv⟩ := support_nonempty.mpr h.ne
  let m := Finsupp.weight (Row.rowWeight i) v
  let Q := Row.subst (Row.double i) P - C ((2 : ℂ)^m) * P
  have hc (u) : Q.coeff u =
      (2 : ℂ)^Finsupp.weight (Row.rowWeight i) u * P.coeff u - 2^m * P.coeff u := by
    rw [show Q = _ from rfl,AddMonoidAlgebra.coeff_sub,sub_apply,Row.double_coeff,coeff_C_mul]
  have hh : Q.support ⊂ P.support := by
    have hs : Q.support ⊆ P.support := by
      intro u hu
      by_contra hn
      exact mem_support_iff.mp hu (by rw [hc,notMem_support_iff.mp hn]; ring)
    exact (Finset.ssubset_iff_of_subset hs).mpr ⟨v,hv,notMem_support_iff.mpr (by rw [hc]; exact sub_self _)⟩
  have hq : Residual d Q := by
    unfold Q
    rw [← double_act]
    exact (h.toResidual.act _).sub (h.toResidual.scale _)
  have hz : Q = 0 := by
    by_contra hne
    exact (Finset.card_lt_card hh).not_ge
      (h.small Q hne hq (Finset.sup_mono hh.1))
  refine ⟨m,?_⟩
  intro u hu
  have he := hc u
  rw [hz,AddMonoidAlgebra.coeff_zero,zero_apply,eq_comm,sub_eq_zero] at he
  apply Nat.pow_right_injective (a := 2) le_rfl
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_right_cancel₀ hu he

end IsoComm.Three
