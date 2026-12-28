import Proof.DetKernel
import Proof.RowDegree

/-!
# Highest-weight reductions in the number of rows

If interpolation fails, a nonzero orthogonal residual can be chosen with
minimal row height, and then minimal support. Such a residual is homogeneous
in every row and fixed by every triangular unipotent row operation.
-/

noncomputable section
namespace IsoComm.Chart.FischerRows
open MvPolynomial Matrix Fischer Three

variable {n r d : ℕ} {P Q : PolyR n r}

abbrev SlotDegree (d : ℕ) (P : PolyR n r) :=
  IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)

structure Residual (d : ℕ) (P : PolyR n r) : Prop where
  column : SlotDegree d P
  pair : PairDivisible d P
  orth : ∀ Q, Generated d Q → form P Q = 0

theorem Residual.act (L : Fin r → Fin r → ℂ) (h : Residual d P) : Residual d (FischerRows.act L P) where
  column := act_weight L h.column
  pair := act_pair L h.pair
  orth Q hQ := by rw [act_adjoint,h.orth _ (act_generated _ hQ)]

theorem Residual.sub (h : Residual d P) (k : Residual d Q) : Residual d (P-Q) where
  column := IsWeightedHomogeneous.sub h.column k.column
  pair := by
    intro i j hij g a b c u v
    rw [pairPolynomial,map_sub]
    exact dvd_sub (h.pair i j hij g a b c u v) (k.pair i j hij g a b c u v)
  orth R hR := by rw [sub_left,h.orth R hR,k.orth R hR,sub_zero]

theorem Residual.scale (c : ℂ) (h : Residual d P) : Residual d (C c * P) where
  column := by simpa [SlotDegree] using (isWeightedHomogeneous_C (columnWeight n r) c).mul h.column
  pair := by
    intro i j hij g a b z u v
    rw [pairPolynomial,map_mul]
    exact dvd_mul_of_dvd_right (h.pair i j hij g a b z u v) _
  orth R hR := by rw [C_mul',smul_left,h.orth R hR,mul_zero]

theorem Residual.not_generated (h : Residual d P) (hne : P ≠ 0) : ¬ Generated d P :=
  fun hg => hne (Fischer.definite (h.orth _ hg))


theorem residual_exists (hw : SlotDegree d P) (hp : PairDivisible d P)
    (hn : ¬ Generated d P) : ∃ Q : PolyR n r, Q ≠ 0 ∧ Residual d Q := by
  obtain ⟨Q,hg,ho⟩ := project P d
  refine ⟨Q, fun h => hn (by simpa [h] using hg), ?_, ?_, ho⟩
  · simpa using hw.sub hg.weight
  · intro i j hij g a b c u v
    simpa [pairPolynomial] using dvd_sub (hp i j hij g a b c u v)
      (hg.pair i j hij g a b c u v)

def height : VarsR n r → ℕ
  | .inl (i,_) => i.val
  | .inr _ => 0

def top (P : PolyR n r) := P.support.sup (Finsupp.weight height)

structure Highest (d : ℕ) (P : PolyR n r) extends Residual d P where
  ne : P ≠ 0
  min : ∀ Q : PolyR n r, Q ≠ 0 → Residual d Q → top P ≤ top Q
  small : ∀ Q : PolyR n r, Q ≠ 0 → Residual d Q → top Q ≤ top P → P.support.card ≤ Q.support.card



theorem highest_exists (h : ∃ P : PolyR n r, P ≠ 0 ∧ Residual d P) : ∃ P : PolyR n r, Highest d P := by
  classical
  have hex : ∃ t, ∃ P : PolyR n r, P ≠ 0 ∧ Residual d P ∧ top P = t := by
    obtain ⟨P,hP,h⟩ := h
    exact ⟨_,P,hP,h,rfl⟩
  have hs : ∃ k, ∃ P : PolyR n r, P ≠ 0 ∧ Residual d P ∧ top P = Nat.find hex ∧ P.support.card = k := by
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

def shearMatrix (i k : Fin r) (c : ℂ) : Fin r → Fin r → ℂ :=
  fun a b => (if a = b then 1 else 0) + if a = i ∧ k = b then c else 0

def shear (i k : Fin r) (c : ℂ) : PolyR n r →ₐ[ℂ] PolyR n r := act (shearMatrix i k c)

@[simp] theorem shear_entry (i k : Fin r) (c : ℂ) (a : Fin r) (j : Fin n) :
    shear i k c (X (.inl (a,j))) =
      X (.inl (a,j)) + if a = i then C c * X (.inl (k,j)) else 0 := by
  rw [shear,act_entry]
  by_cases ha : a = i <;>
    simp [shearMatrix,ha,apply_ite C,add_mul,ite_mul,Finset.sum_add_distrib]

@[simp] theorem shear_eig (i k : Fin r) (c : ℂ) (s : Fin n ⊕ Fin n) :
    shear i k c (X (.inr s)) = X (.inr s) := act_eig _ _

theorem Highest.shear (h : Highest d P) (i k : Fin r) (hk : k < i) (c : ℂ) :
    FischerRows.shear i k c P = P := by
  have hsub (s : VarsR n r) :
      Below height (height s) (FischerRows.shear i k c (X s) - X s) := by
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
  have hb : Below height (top P) (FischerRows.shear i k c P - P) :=
    below_subst _ hsub (fun _ hm => Finset.le_sup hm)
  apply sub_eq_zero.mp
  by_contra hn
  have he := h.min _ hn ((h.toResidual.act (shearMatrix i k c)).sub h.toResidual)
  obtain ⟨m,hm,he'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hn)
    (Finsupp.weight height)
  exact (hb m (mem_support_iff.mp hm)).not_ge (he.trans_eq he')

def doubleMatrix (i : Fin r) : Fin r → Fin r → ℂ :=
  fun a b => if a = b then (if a = i then 2 else 1) else 0

theorem double_act (i : Fin r) : act (n := n) (doubleMatrix i) = Row.subst (Row.double i) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨a,j⟩|s)
  · rw [act_entry]
    change _ = Row.subst _ (Row.v a j)
    rw [Row.subst_v]
    by_cases ha : a = i <;>
      simp [doubleMatrix,ha,apply_ite C,ite_mul,Row.double,Row.v,map_ofNat]
  · rw [act_eig,Row.subst_eig]

theorem Highest.row_homogeneous (h : Highest d P) (i : Fin r) :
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

end IsoComm.Chart.FischerRows
