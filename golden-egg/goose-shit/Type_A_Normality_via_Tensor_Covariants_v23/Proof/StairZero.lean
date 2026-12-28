import Proof.StairTerms
import Proof.WalkSeparator

/-!
# Layered generators at equal initial levels

When every column starts at the same height, the steps of a fixed layer
all occur at one height. At the first deviation from the diagonal term,
a surviving alternative is necessarily lower in the chronological order.
-/
noncomputable section
namespace IsoComm.Chart.Stair
variable {n d m : ℕ} {x : Fin n → ℕ} {c : Fin m → Fin n}
  {e : Fin d × Fin n ≃ Fin m}

/-- Equal-height steps assigned to one another give a lower colouring,
unless a forbidden alternative annihilates the entire term. -/
lemma lower_of_levels (he : ∀ l i, c (e (l,i)) = i) (σ : Assign n d)
    (hs : σ ≠ 1) (ha : allowed (blockers x c) (color e σ))
    (hl : ∀ l i, Ht x c (e (l,σ l i)).val (σ l i) ≤ Ht x c (e (l,i)).val i) :
    Lower (x,color e σ) (x,c) := by
  have hne : color e σ ≠ c := fun h => hs (color_injective e (h.trans (color_one he).symm))
  obtain ⟨t,hpre,hd⟩ := first_changed hne
  refine lower_step hpre ?_
  rw [encoded_lt]
  have hnt := ha t
  rw [mem_blockers] at hnt
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective t
  have hb := later_step he σ l i hpre
  have hu := (Ht_mono_time x c (σ l i) (show (e (l,i)).val ≤ (e (l,σ l i)).val from hb)).trans
    (hl l i)
  rw [color_apply,he] at hd hnt ⊢
  rcases hu.lt_or_eq with h|h
  · exact .inl h
  · exact .inr ⟨h,lt_of_le_of_ne (le_of_not_gt fun hlt => hnt ⟨hlt,h.symm⟩) hd⟩

lemma equal_layer_level (hc : ∀ i, degree c i = d)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (l : Fin d) (i j : Fin n) (hx : x i = x j) :
    Ht x c (e (l,i)).val i = Ht x c (e (l,j)).val j := by
  have hi := (prior_lt_degree c (e (l,i))).trans_eq (hc _)
  have hj := (prior_lt_degree c (e (l,j))).trans_eq (hc _)
  rw [(he l i).1] at hi
  rw [(he l j).1] at hj
  have h : (x i + prior c (e (l,i)) i) ≡ (x j + prior c (e (l,j)) j) [MOD d] :=
    (he l i).2.trans (he l j).2.symm
  rw [hx] at h
  have hq := (Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt hi hj
  exact congrArg₂ (· + ·) hx hq

theorem realize_constant (hc : ∀ i, degree c i = d) (hx : ∀ i j, x i = x j) :
    Realize d (x,c) := by
  obtain ⟨e,he⟩ := layers x c hc
  have he' (l i) := (he l i).1
  refine realize_of_assignment e 0 x (color_one he') (by rw [height_zero,zero_add]) ?_
  intro σ hs ha
  rw [height_zero,zero_add]
  apply lower_of_levels he' σ hs ha
  exact fun l i => (equal_layer_level hc he l _ _ (hx _ _)).le

theorem realize_zero (hc : ∀ i, degree c i = d) : Realize d (0,c) :=
  realize_constant hc (fun _ _ => rfl)

end IsoComm.Chart.Stair
