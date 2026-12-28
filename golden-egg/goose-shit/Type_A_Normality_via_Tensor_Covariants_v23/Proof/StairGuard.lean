import Proof.StairThree
import Proof.StairEliminate

/-!
# Row factors for three-column layers

In an ordinary layer orient a bad pair by the order of its two steps.
In the exceptional layer both forbidden alternatives point towards
column two. Orientation affects only the sign of a diagonal factor.
-/
noncomputable section
namespace IsoComm.Chart.Stair.Three
open MvPolynomial

variable {m d : ℕ}
variable (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d))

def blockAt (l : Fin d) (i j : Fin 3) : Prop :=
  badAt x c e k V l i j ∧ (if l ∈ V then i < j else e (l,i) < e (l,j))

instance (l : Fin d) (i j : Fin 3) : Decidable (blockAt x c e k V l i j) := by
  unfold blockAt; split <;> infer_instance

def guard (t : Fin m) : Finset (Fin 3) :=
  Finset.univ.filter (blockAt x c e k V (e.symm t).1 (e.symm t).2)

@[simp] lemma mem_guard (l : Fin d) (i j : Fin 3) :
    j ∈ guard x c e k V (e (l,i)) ↔ blockAt x c e k V l i j := by
  simp [guard]

def entryGuard (l : Fin d) (i j : Fin 3) : Y 3 :=
  if blockAt x c e k V l i j then (X i - X j) else 1

lemma entryGuard_self (l : Fin d) (i : Fin 3) : entryGuard x c e k V l i i = 1 := by
  simp [entryGuard,blockAt]

lemma entryGuard_pair (l : Fin d) (i j : Fin 3) :
    entryGuard x c e k V l i j * entryGuard x c e k V l j i ∣
      if badAt x c e k V l i j then X i - X j else 1 := by
  have hn : blockAt x c e k V l i j → ¬ blockAt x c e k V l j i := by
    rintro ⟨_,h⟩ ⟨_,g⟩
    split at h <;> split at g <;> first | contradiction | exact h.asymm g
  have hb : blockAt x c e k V l j i → badAt x c e k V l i j := by
    rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩
    exact ⟨⟨h₁.symm,by grind⟩,h₃.symm⟩
  unfold entryGuard
  by_cases h : blockAt x c e k V l i j
  · rw [ite_eq_left h,ite_eq_right (hn h),ite_eq_left h.1,mul_one]
  by_cases g : blockAt x c e k V l j i
  · rw [ite_eq_right h,ite_eq_left g,ite_eq_left (hb g),one_mul,← neg_sub (X i : Y 3) (X j)]
    exact neg_dvd.mpr (dvd_refl _)
  rw [ite_eq_right h,ite_eq_right g,one_mul]
  exact one_dvd _

lemma entryGuard_layer (l : Fin d) :
    (∏ i, ∏ j, entryGuard x c e k V l i j) ∣
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
        if badAt x c e k V l i j then X i - X j else 1 := by
  let U := entryGuard x c e k V l
  have he : (∏ i, ∏ j, U i j) =
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), U i j * U j i := by
    have hh (i) : U i i = 1 := entryGuard_self ..
    simp only [Finset.prod_filter,Fin.prod_univ_three,hh]
    norm_num
    ac_rfl
  rw [he]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ =>
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => entryGuard_pair ..

lemma guard_dvd (h : Ratchet x c e k V) :
    factor (guard x c e k V) c ∣ factor (blockers x c) c := by
  have he : factor (guard x c e k V) c = ∏ l, ∏ i, ∏ j, entryGuard x c e k V l i j := by
    rw [factor,← e.prod_comp,Fintype.prod_prod_type]
    simp only [h.steps,guard,Equiv.symm_apply_apply,Finset.prod_filter,entryGuard]
  rw [he,factor_blockers]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun l _ => entryGuard_layer x c e k V l)) ?_
  rw [Finset.prod_comm]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
  rw [← Finset.prod_filter,Finset.prod_const]
  exact pow_dvd_pow _ (h.cap i j (Finset.mem_filter.mp hj).2)

end IsoComm.Chart.Stair.Three
