import Proof.RowTranslate
import Mathlib.RingTheory.Regular.Flat

/-!
# Translation supplies an additional regular coordinate

In a quotient by any selected y-variables, a vector killed by xᵢ has
translates killed by xᵢ+c. Interpolation recovers the original vector
from finitely many translates with c nonzero, forcing it to vanish.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial RingTheory.Sequence
open scoped Pointwise

variable {n r d : ℕ}

namespace Translation

lemma separated {M : Type*} [AddCommGroup M] [Module (Coeff n) M]
    (x : Coeff n) (P : M) (hx : x • P = 0) (S : Finset ℕ) (Q : ℕ → M)
    (he : P = ∑ i ∈ S, Q i) (hq : ∀ i, (x + C (node i)) • Q i = 0) : P = 0 := by
  let W (T : Finset ℕ) := ∏ i ∈ T, (x + C (node i))
  have h (T : Finset ℕ) : W T • P = (C (∏ i ∈ T, node i) : Coeff n) • P := by
    induction T using Finset.induction_on with
    | empty => simp [W]
    | @insert i T hi ih =>
      rw [show W (insert i T) = (x+C (node i))*W T from Finset.prod_insert hi,
        mul_smul, ih, add_smul, smul_comm x, hx, smul_zero, zero_add,
        Finset.prod_insert hi,map_mul,mul_smul]
  have hz : W S • P = 0 := by
    rw [he, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [show W S = (x+C (node i))*W (S.erase i) from
      (Finset.mul_prod_erase S (fun i => x+C (node i)) hi).symm, mul_comm, mul_smul,
      hq, smul_zero]
  have hu : IsUnit (C (∏ i ∈ S, node i) : Coeff n) :=
    (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => node_ne i))).map C
  rw [h, hu.smul_eq_zero] at hz
  exact hz

lemma shift_first (t : Coeff n) (j : Fin n) (P : generated n r d) :
    (horizontal n r d).shift t (first j • P) =
      (first j + t) • (horizontal n r d).shift t P := by
  apply Subtype.ext
  change translateX _ (first j • P.val) = (first j + t) • translateX _ P.val
  rw [smul_eq,smul_eq,include_first,map_add,include_first,map_mul]
  simp [x,translateXVar]

lemma shift_second (t : Coeff n) (j : Fin n) (P : generated n r d) :
    (horizontal n r d).shift t (second j • P) =
      second j • (horizontal n r d).shift t P := by
  apply Subtype.ext
  change translateX _ (second j • P.val) = second j • translateX _ P.val
  rw [smul_eq,smul_eq,include_second,map_mul]
  simp [y,translateXVar]

lemma shift_ideal (t : Coeff n) (L : List (Fin n)) (P : generated n r d)
    (h : P ∈ (Ideal.ofList (L.map second) • ⊤ : Submodule (Coeff n) (generated n r d))) :
    (horizontal n r d).shift t P ∈
      (Ideal.ofList (L.map second) • ⊤ : Submodule (Coeff n) (generated n r d)) := by
  induction L generalizing P with
  | nil =>
    simp only [List.map_nil,Ideal.ofList_nil,Submodule.bot_smul,Submodule.mem_bot] at h ⊢
    rw [h, Action.shift_zero]
  | cons j L ih =>
    rw [List.map_cons,Ideal.ofList_cons_smul,Submodule.mem_sup] at h ⊢
    obtain ⟨A,hA,B,hB,rfl⟩ := h
    obtain ⟨U,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hA
    rw [Action.shift_add,shift_second]
    exact ⟨_,Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top,_,ih B hB,rfl⟩

theorem regular_mod_y (n r d : ℕ) (L : List (Fin n)) (j : Fin n) :
    IsSMulRegular ((generated n r d) ⧸
      (Ideal.ofList (L.map second) • ⊤ : Submodule (Coeff n) (generated n r d))) (first j) := by
  let N : Submodule (Coeff n) (generated n r d) := Ideal.ofList (L.map second) • ⊤
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro P hP
  let A := horizontal n r d
  obtain ⟨S,hS⟩ := A.formula_sum P
  have he := congrArg N.mkQ (hS 0)
  rw [Action.zero_shift, map_sum] at he
  have hx : first j • N.mkQ P = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hP
  change P ∈ N
  rw [← Submodule.Quotient.mk_eq_zero]
  refine separated (first j) (N.mkQ P) hx S _ he (fun i => ?_)
  rw [← map_smul, smul_comm, ← shift_first]
  apply (Submodule.Quotient.mk_eq_zero N).mpr
  exact N.smul_mem _ (shift_ideal _ _ _ hP)

theorem append_x (L : List (Fin n)) (j : Fin n)
    (h : IsWeaklyRegular (generated n r d) (L.map second)) :
    IsWeaklyRegular (generated n r d) (L.map second ++ [first j]) := by
  rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff]
  exact ⟨h,regular_mod_y _ _ _ L j⟩


lemma vertical_second (t : Coeff n) (j : Fin n) (P : generated n r d) :
    (vertical n r d).shift t (second j • P) =
      (second j + t) • (vertical n r d).shift t P := by
  apply Subtype.ext
  change translateY _ (second j • P.val) = (second j + t) • translateY _ P.val
  rw [smul_eq,smul_eq,include_second,map_add,include_second,map_mul]
  simp [y,translateYVar]

lemma Action.shift_difference (A : Action n r d) (t : Coeff n) (P : generated n r d) :
    P - A.shift (-t) P ∈ (t • ⊤ : Submodule (Coeff n) (generated n r d)) := by
  obtain ⟨S,hS⟩ := A.formula_sum P
  have h0 := hS 0
  rw [Action.zero_shift] at h0
  rw [hS (-t)]
  nth_rw 1 [h0]
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  erw [← sub_smul _ _ (A.shift (C (node i)) P)]
  have h := Polynomial.sub_dvd_eval_sub (0 : Coeff n) (-t) ((basis S i).map C)
  rw [zero_sub,neg_neg,Polynomial.eval_map,Polynomial.eval_map] at h
  obtain ⟨w,hw⟩ := h
  rw [hw,mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

lemma regular_second (j : Fin n) : IsSMulRegular (generated n r d) (second j) := by
  rw [isSMulRegular_submodule_iff_right_eq_zero_of_smul]
  intro P _ h
  rw [smul_eq, include_second] at h
  exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)

lemma regular_second_pair {i j : Fin n} (hij : i ≠ j) :
    IsWeaklyRegular (generated n r d) [second i,second j] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨regular_second _,?_⟩
  unfold QuotSMulTop
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro P hP
  obtain ⟨Q,_,hQ⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hP
  let A := vertical n r d
  have he := congrArg (A.shift (-second i)) hQ
  unfold A at he
  rw [vertical_second,vertical_second,add_neg_cancel,zero_smul] at he
  have hn : (includeCoeff r (second j + -second i)) ≠ 0 := by
    rw [← sub_eq_add_neg, map_sub, include_second, include_second]
    exact sub_ne_zero.mpr (X_injective.ne (by simp [hij.symm]))
  have h0 : A.shift (-second i) P = 0 := by
    apply Subtype.ext
    exact (mul_eq_zero.mp (congrArg Subtype.val he.symm)).resolve_left hn
  have hr := A.shift_difference (second i) P
  rwa [h0,sub_zero] at hr

end Translation
end IsoComm.Chart.Row
