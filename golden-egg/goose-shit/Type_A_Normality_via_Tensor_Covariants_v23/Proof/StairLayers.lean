import Proof.StairFactor
import Mathlib.Data.Nat.ModEq

/-!
# Splitting a balanced path into determinant layers

The successive steps of a fixed colour have consecutive heights. Taking
the height modulo the common degree therefore pairs each step with a
unique layer and colour.
-/

namespace IsoComm.Chart.Stair
variable {n m d : ℕ}

def prior (c : Fin m → Fin n) (t : Fin m) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun s => s.val < t.val ∧ c s = i)).card

lemma prior_lt_degree (c : Fin m → Fin n) (t : Fin m) :
    prior c t (c t) < degree c (c t) := by
  unfold prior degree
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨t,by simp,by simp⟩
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.2⟩

lemma prior_strict (c : Fin m → Fin n) {s t : Fin m} (hst : s < t) :
    prior c s (c s) < prior c t (c s) := by
  unfold prior
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨s,by simp [hst],by simp⟩
  intro u hu
  obtain ⟨_,lt,eq⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans hst,eq⟩

lemma Ht_step_bounds (x : Fin n → ℕ) (c : Fin m → Fin n)
    (hc : ∀ i, degree c i = d) (t : Fin m) :
    x (c t) ≤ Ht x c t.val (c t) ∧ Ht x c t.val (c t) < x (c t) + d := by
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left ((prior_lt_degree c t).trans_eq (hc _)) _⟩

lemma step_unique (x : Fin n → ℕ) (c : Fin m → Fin n)
    (hc : ∀ i, degree c i = d) {s t : Fin m}
    (h : c s = c t) (he : Ht x c s.val (c s) % d = Ht x c t.val (c t) % d) : s = t := by
  change (x (c s) + prior c s (c s)) ≡ (x (c t) + prior c t (c t)) [MOD d] at he
  have hs := (prior_lt_degree c s).trans_eq (hc _)
  have ht := (prior_lt_degree c t).trans_eq (hc _)
  rw [h] at hs he
  have hp := (Nat.ModEq.add_left_cancel' _ he).eq_of_lt_of_lt hs ht
  rcases lt_trichotomy s t with hst|hst|hst
  · have hh := prior_strict c hst
    rw [h] at hh
    exact (hh.ne hp).elim
  · exact hst
  · exact ((prior_strict c hst).ne hp.symm).elim

lemma degree_sum (c : Fin m → Fin n) : (∑ i, degree c i) = m := by
  simp only [degree,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem layers (x : Fin n → ℕ) (c : Fin m → Fin n) (hc : ∀ i, degree c i = d) :
    ∃ e : Fin d × Fin n ≃ Fin m, ∀ l i, c (e (l,i)) = i ∧
      Ht x c (e (l,i)).val i % d = l.val := by
  have hd (t : Fin m) : 0 < d :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) ((prior_lt_degree c t).trans_eq (hc _))
  let g (t : Fin m) : Fin d × Fin n :=
    (⟨Ht x c t.val (c t) % d,Nat.mod_lt _ (hd t)⟩,c t)
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun s t he => step_unique x c hc (congrArg Prod.snd he)
      (congrArg (fun p : Fin d × Fin n => p.1.val) he),?_⟩
    have hh := degree_sum c
    simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact hh.symm
  let e := Equiv.ofBijective g hg
  refine ⟨e.symm,fun l i => ?_⟩
  have hi : c (e.symm (l,i)) = i := congrArg Prod.snd (e.apply_symm_apply (l,i))
  refine ⟨hi,?_⟩
  have hl : Ht x c (e.symm (l,i)).val (c (e.symm (l,i))) % d = l.val :=
    congrArg (fun p : Fin d × Fin n => p.1.val) (e.apply_symm_apply (l,i))
  rwa [hi] at hl

lemma color_one {e : Fin d × Fin n ≃ Fin m} {c : Fin m → Fin n}
    (he : ∀ l i, c (e (l,i)) = i) : color e 1 = c := by
  funext t
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective t
  rw [color_apply,he]
  rfl

end IsoComm.Chart.Stair
