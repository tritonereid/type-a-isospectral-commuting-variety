import Proof.StairZero

/-!
# Weights obtained by dividing the step heights

The quotient and remainder of a step height give its exponent and
layer. Dividing d consecutive levels by d and adding the quotients gives
their initial level. Within each layer the quotients are monotone in the
initial levels.
-/

namespace IsoComm.Chart.Stair

variable {n d m : ℕ} {x : Fin n → ℕ} {c : Fin m → Fin n}
  {e : Fin d × Fin n ≃ Fin m}

def weight (d : ℕ) (x : Fin n → ℕ) (c : Fin m → Fin n) (t : Fin m) : ℕ :=
  Ht x c t.val (c t) / d

lemma layer_sum (hd : 0 < d) (b : ℕ) :
    (∑ i : Fin d, (b+i.val)/d) = b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (b+i)/d)]
  induction b with
  | zero =>
    exact Finset.sum_eq_zero fun i hi => Nat.div_eq_of_lt (by simpa using Finset.mem_range.mp hi)
  | succ b ih =>
    have hs := Finset.sum_range_succ' (fun i => (b+i)/d) d
    rw [Finset.sum_range_succ,ih,Nat.add_div_right _ hd] at hs
    simp only [Nat.add_zero] at hs
    simp only [show ∀ i : ℕ, b + 1 + i = b + (i+1) from
      fun i => by omega]
    omega

lemma prior_bijective (hc : ∀ i, degree c i = d) (he : ∀ l i, c (e (l,i)) = i)
    (i : Fin n) :
    ∃ p : Equiv.Perm (Fin d), ∀ l, (p l).val = prior c (e (l,i)) i := by
  have hl (l : Fin d) : prior c (e (l,i)) i < d := by
    have h := (prior_lt_degree c (e (l,i))).trans_eq (hc _)
    rwa [he] at h
  let p (l : Fin d) : Fin d := ⟨prior c (e (l,i)) i,hl l⟩
  have hp : Function.Injective p := by
    intro l k h
    have hh : prior c (e (l,i)) i = prior c (e (k,i)) i := congrArg Fin.val h
    rcases lt_trichotomy (e (l,i)) (e (k,i)) with hl|hl|hl
    · have hu := prior_strict c hl
      rw [he] at hu
      exact (hu.ne hh).elim
    · exact congrArg Prod.fst (e.injective hl)
    · have hu := prior_strict c hl
      rw [he] at hu
      exact (hu.ne hh.symm).elim
  exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,fun _ => rfl⟩

lemma weight_total (x : Fin n → ℕ) (hd : 0 < d) (hc : ∀ i, degree c i = d)
    (he : ∀ l i, c (e (l,i)) = i) : height e (weight d x c) 1 = x := by
  funext i
  obtain ⟨p,hp⟩ := prior_bijective hc he i
  refine Eq.trans ?_ (layer_sum hd (x i))
  rw [← Equiv.sum_comp p (fun l => (x i + l.val)/d)]
  refine Finset.sum_congr rfl fun l _ => ?_
  change weight d x c (e (l,i)) = _
  rw [weight,he,hp]
  rfl

lemma level_identity
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (l : Fin d) (i : Fin n) :
    d * weight d x c (e (l,i)) + l.val = Ht x c (e (l,i)).val i := by
  rw [weight,(he l i).1,← (he l i).2,Nat.div_add_mod]

lemma weight_mono (hc : ∀ i, degree c i = d)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (l : Fin d) {i j : Fin n} (hx : x i ≤ x j) :
    weight d x c (e (l,i)) ≤ weight d x c (e (l,j)) := by
  have hi := Ht_step_bounds x c hc (e (l,i))
  have hj := Ht_step_bounds x c hc (e (l,j))
  rw [(he l i).1,← level_identity he] at hi
  rw [(he l j).1,← level_identity he] at hj
  by_contra! hl
  have hh := Nat.mul_le_mul_left d (show weight d x c (e (l,j))+1 ≤ weight d x c (e (l,i)) from hl)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

end IsoComm.Chart.Stair
