import Proof.StairOrder
import Proof.WalkCount
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Affine rotation of a polarized path

Rotate the labels once and increment the level of the label moved to 0.
All encoded heights increase by one. At the cut, a crossing changes to
a crossing in the opposite direction, whose count is the same since the
two columns receive equal numbers of increments.
-/

namespace IsoComm.Chart.Stair.Affine

variable {n m d : ℕ}

abbrev cycle (n : ℕ) := finRotate (n+1)

lemma cycle_cast (i : Fin n) : cycle n i.castSucc = i.succ := finRotate_of_lt i.isLt
lemma cycle_last (n : ℕ) : cycle n (Fin.last n) = 0 := finRotate_last

def levels (x : Fin (n+1) → ℕ) (j : Fin (n+1)) : ℕ :=
  x ((cycle n).symm j) + if j = 0 then 1 else 0

def steps (c : Fin m → Fin (n+1)) := cycle n ∘ c

def rotate (z : Idx (n+1) m) : Idx (n+1) m := (levels z.1,steps z.2)

lemma levels_cycle (x : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    levels x (cycle n i) = x i + if i = Fin.last n then 1 else 0 := by
  rw [levels,Equiv.symm_apply_apply,← cycle_last n]
  simp only [(cycle n).injective.eq_iff]

lemma levels_succ (x : Fin (n+1) → ℕ) (i : Fin n) : levels x i.succ = x i.castSucc := by
  rw [← cycle_cast,levels_cycle,ite_eq_right (Fin.castSucc_ne_last i),add_zero]

lemma levels_zero (x : Fin (n+1) → ℕ) : levels x 0 = x (Fin.last n) + 1 := by
  rw [← cycle_last n,levels_cycle,ite_eq_left rfl]

lemma levels_sum (x : Fin (n+1) → ℕ) : ∑ i, levels x i = (∑ i, x i) + 1 := by
  rw [← Equiv.sum_comp (cycle n) (levels x)]
  simp only [levels_cycle,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma rotate_inj : Function.Injective (rotate (n:=n) (m:=m)) := by
  intro z w h
  refine Prod.ext ?_ ?_
  · funext i
    have hh := congrFun (congrArg Prod.fst h) (cycle n i)
    change levels z.1 (cycle n i) = levels w.1 (cycle n i) at hh
    rwa [levels_cycle,levels_cycle,Nat.add_right_cancel_iff] at hh
  · exact funext fun t => (cycle n).injective (congrFun (congrArg Prod.snd h) t)

lemma degree_cycle (c : Fin m → Fin (n+1)) (i : Fin (n+1)) :
    degree (steps c) (cycle n i) = degree c i := by
  simp only [degree,steps,Function.comp_apply,(cycle n).injective.eq_iff]

lemma degree_steps {c : Fin m → Fin (n+1)} (h : ∀ i, degree c i = d) :
    ∀ i, degree (steps c) i = d := by
  intro i
  obtain ⟨j,rfl⟩ := (cycle n).surjective i
  rw [degree_cycle,h]

lemma ht_cycle (x : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    ht (levels x) (cycle n i) = ht x i + 1 := by
  cases i using Fin.lastCases with
  | last =>
    rw [ht,ht,cycle_last,levels_zero,Fin.val_zero,Fin.val_last,Nat.mul_add,Nat.mul_one]
    omega
  | cast i =>
    rw [ht,ht,cycle_cast,levels_succ,Fin.val_succ,Fin.val_castSucc]
    omega

lemma Ht_cycle (x : Fin (n+1) → ℕ) (c : Fin m → Fin (n+1)) (t : ℕ) (i : Fin (n+1)) :
    Ht (levels x) (steps c) t (cycle n i) =
      Ht x c t i + if i = Fin.last n then 1 else 0 := by
  simp only [Ht,levels_cycle,steps,Function.comp_apply,(cycle n).injective.eq_iff]
  omega

lemma encode_cycle (x : Fin (n+1) → ℕ) (c : Fin m → Fin (n+1)) (t : ℕ) (i : Fin (n+1)) :
    (n+1)*Ht (levels x) (steps c) t (cycle n i) + (cycle n i).val =
      (n+1)*Ht x c t i + i.val + 1 := by
  have he := ht_cycle (Ht x c t) i
  rw [ht,ht,levels_cycle] at he
  rwa [Ht_cycle]

lemma lower_rotate {z a : Idx (n+1) m} (h : Lower z a) : Lower (rotate z) (rotate a) := by
  rcases h with ⟨i,hi,h⟩|⟨hx,t,hpre,hlt⟩
  · left
    refine ⟨cycle n i,?_,?_⟩
    · simpa only [rotate,ht_cycle,Nat.add_lt_add_iff_right] using hi
    intro j
    obtain ⟨k,rfl⟩ := (cycle n).surjective j
    simpa only [rotate,ht_cycle,Nat.add_lt_add_iff_right] using h k
  · right
    refine ⟨congrArg levels hx,t,fun u hu => congrArg (cycle n) (hpre u hu),?_⟩
    change (n+1)*Ht (levels a.1) (steps a.2) t.val (cycle n (z.2 t)) + (cycle n (z.2 t)).val <
      (n+1)*Ht (levels a.1) (steps a.2) t.val (cycle n (a.2 t)) + (cycle n (a.2 t)).val
    rwa [encode_cycle,encode_cycle,Nat.add_lt_add_iff_right]

end IsoComm.Chart.Stair.Affine
