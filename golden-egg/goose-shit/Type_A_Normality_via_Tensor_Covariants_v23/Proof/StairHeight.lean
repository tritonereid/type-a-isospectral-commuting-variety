import Proof.StairThree
import Proof.StairWF
import Proof.StairTerms
import Proof.WalkSeparator

/-!
# Exponent comparison for three-column layers

An extra unit in column zero always lowers the exponent. With the unit
in column one, equality is possible only if each layer preserves its
exponents. In particular column two is then determined by the layer sum.
-/
namespace IsoComm.Chart.Stair.Three
variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
    {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {V : Finset (Fin d)}

def readLayer (e : Fin d × Fin 3 ≃ Fin m) (k : Fin d → Fin 3 → ℕ)
    (t : Fin m) := k (e.symm t).1 (e.symm t).2

@[simp] lemma readLayer_apply (l : Fin d) (i : Fin 3) :
    readLayer e k (e (l,i)) = k l i := by simp [readLayer]

def tick (j i : Fin 3) : ℕ := if i = j then 1 else 0

def level (k : Fin d → Fin 3 → ℕ) (σ : Assign 3 d) (i : Fin 3) :=
  ∑ l, k l ((σ l).symm i)

lemma height_read (σ : Assign 3 d) :
    height e (readLayer e k) σ = level k σ := by
  funext i
  simp only [height,level,readLayer_apply]

variable (h : Ratchet x c e k V)
include h

lemma Ratchet.max (l : Fin d) (i : Fin 3) : k l i ≤ k l 1 := by
  fin_cases i
  · exact (h.zero l).le.trans (Nat.zero_le _)
  · exact le_rfl
  · exact h.le l

lemma Ratchet.bound (σ : Assign 3 d) (i : Fin 3) : level k σ i < x 1 := by
  rw [← h.sum_one]
  exact Nat.lt_succ_of_le (Finset.sum_le_sum fun l _ => h.max l _)

lemma Ratchet.layer_total (σ : Assign 3 d) (l : Fin d) :
    k l ((σ l).symm 0) + k l ((σ l).symm 1) + k l ((σ l).symm 2) = k l 1 + k l 2 := by
  have he := Equiv.sum_comp (σ l).symm (k l)
  simpa only [Fin.sum_univ_three,h.zero,zero_add] using he

lemma Ratchet.level_total (σ : Assign 3 d) :
    level k σ 0 + level k σ 1 + level k σ 2 + 1 = x 1 + x 2 := by
  rw [← h.sum_one,← h.sum_two]
  simp only [level,← Finset.sum_add_distrib,h.layer_total]
  rw [Finset.sum_add_distrib]
  omega

lemma Ratchet.level_id (hx : x 0 = 0) : level k 1 + tick 1 = x := by
  have he (i : Fin 3) : level k 1 i = ∑ l, k l i := rfl
  funext i
  fin_cases i
  · simp [he,tick,h.zero,hx]
  · simpa [he,tick] using h.sum_one
  · simpa [he,tick] using h.sum_two

lemma Ratchet.before_zero (σ : Assign 3 d) : Before (level k σ + tick 0) x := by
  refine ⟨1,ht_lt.mpr (by simpa [tick] using h.bound σ 1),?_⟩
  intro j _
  have hj := h.bound σ j
  rw [ht,ht,encoded_lt,Pi.add_apply,tick]
  by_cases he : j = 0
  · rw [ite_eq_left he]
    exact (show level k σ j + 1 ≤ x 1 from hj).lt_or_eq.imp_right
      (fun h => ⟨h,by rw [he];decide⟩)
  exact .inl (by rwa [ite_eq_right he,Nat.add_zero])

lemma Ratchet.compare (hx : x 0 = 0) (σ : Assign 3 d) :
    Before (level k σ + tick 1) x ∨ level k σ + tick 1 = x := by
  have hb := h.bound σ 1
  by_cases h1 : level k σ 1 + 1 = x 1
  · have ht' := h.level_total σ
    by_cases h2 : level k σ 2 = x 2
    · right
      funext i
      fin_cases i <;> norm_num [tick] <;> omega
    left
    refine ⟨2,ht_lt.mpr (by norm_num [tick]; omega),?_⟩
    intro j hj
    fin_cases j <;> norm_num [ht,tick,show (2:Fin 3).val = 2 from rfl] at hj ⊢ <;> omega
  left
  refine ⟨1,ht_lt.mpr (by norm_num [tick]; omega),?_⟩
  intro j hj
  have hj' := h.bound σ j
  rw [ht,ht,encoded_lt,Pi.add_apply,tick]
  left
  by_cases he : j = 1
  · rw [ite_eq_left he,he]; omega
  exact (by rwa [ite_eq_right he,Nat.add_zero])

lemma Ratchet.fixed_levels (hx : x 0 = 0) (σ : Assign 3 d) (he : level k σ + tick 1 = x)
    (l : Fin d) (i : Fin 3) : k l ((σ l).symm i) = k l i := by
  have hu : level k σ 1 = ∑ q, k q 1 := by
    have ht := congrFun he 1
    simpa only [Pi.add_apply,tick,ite_true,← h.sum_one,Nat.add_right_cancel_iff] using ht
  have h1 : k l ((σ l).symm 1) = k l 1 := by
    by_contra hne
    have hw : level k σ 1 < ∑ q, k q 1 := Finset.sum_lt_sum
      (fun q _ => h.max q ((σ q).symm 1)) ⟨l,Finset.mem_univ _,(h.max l _).lt_of_ne hne⟩
    exact hw.ne hu
  have h0 : k l ((σ l).symm 0) = 0 := by
    have ht := congrFun he 0
    have hv : level k σ 0 = 0 := by simpa [tick,hx] using ht
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:=fun q => k q ((σ q).symm 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hv.le)
  have ht := h.layer_total σ l
  fin_cases i
  · exact h0.trans (h.zero l).symm
  · exact h1
  · change k l ((σ l).symm 2) = k l 2
    omega

end IsoComm.Chart.Stair.Three
