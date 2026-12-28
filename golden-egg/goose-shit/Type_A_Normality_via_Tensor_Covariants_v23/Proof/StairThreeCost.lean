import Proof.StairThreeGrid
import Proof.StairCross

/-!
# Charging the bad comparisons to crossings

A cut at which the order has changed allows us to mix the two counts
while retaining one extra factor for the exceptional layer.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {i j : Fin 3} {l : Fin d}

open Separator Affine

lemma forward (hij : i < j)
    (hh : Ht x c (e (l,i)).val i = Ht x c (e (l,j)).val j)
    (hb : bad x c e l i j) :
    e (l,i) < e (l,j) ∧ Ht x c (e (l,i)).val i = Ht x c (e (l,i)).val j := by
  rcases hb with ⟨ht,hu⟩|⟨ht,hu⟩
  · have hv : Ht x c (e (l,i)).val j ≤ Ht x c (e (l,j)).val j :=
      Ht_mono_time x c j (Fin.le_iff_val_le_val.mp ht.le)
    rw [Stair.ht,Stair.ht,encoded_lt] at hu
    exact ⟨ht,by omega⟩
  · have hv : Ht x c (e (l,j)).val i ≤ Ht x c (e (l,i)).val i :=
      Ht_mono_time x c i (Fin.le_iff_val_le_val.mp ht.le)
    rw [Stair.ht,Stair.ht,encoded_lt] at hu
    omega

lemma backward (hij : i < j)
    (hh : Ht x c (e (l,i)).val i = Ht x c (e (l,j)).val j + 1)
    (hb : bad x c e l i j) :
    e (l,j) < e (l,i) ∧ Ht x c (e (l,j)).val j + 1 = Ht x c (e (l,j)).val i := by
  rcases hb with ⟨ht,hu⟩|⟨ht,hu⟩
  · have hv : Ht x c (e (l,i)).val j ≤ Ht x c (e (l,j)).val j :=
      Ht_mono_time x c j (Fin.le_iff_val_le_val.mp ht.le)
    rw [Stair.ht,Stair.ht,encoded_lt] at hu
    omega
  · have hv : Ht x c (e (l,j)).val i ≤ Ht x c (e (l,i)).val i :=
      Ht_mono_time x c i (Fin.le_iff_val_le_val.mp ht.le)
    rw [Stair.ht,Stair.ht,encoded_lt] at hu
    exact ⟨ht,by omega⟩

lemma count_image {s : Finset (Fin d)} {A : Finset (Fin m)}
    (e : Fin d × Fin 3 ≃ Fin m) (i : Fin 3) (f : ∀ l ∈ s, e (l,i) ∈ A) : s.card ≤ A.card := by
  refine Finset.card_le_card_of_injOn (fun l => e (l,i)) f ?_
  exact fun _ _ _ _ h => congrArg Prod.fst (e.injective h)

lemma count_forward (he : ∀ l i, c (e (l,i)) = i) {s : Finset (Fin d)}
    (f : ∀ l ∈ s, Ht x c (e (l,i)).val i = Ht x c (e (l,i)).val j) :
    s.card ≤ cost x c i j :=
  count_image e i (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he l i,f l hl⟩)

lemma count_backward (hij : i ≠ j) (he : ∀ l i, c (e (l,i)) = i)
    (hc : ∀ i, degree c i = d) {s : Finset (Fin d)}
    (f : ∀ l ∈ s, Ht x c (e (l,j)).val j + 1 = Ht x c (e (l,j)).val i) :
    s.card ≤ cost x c i j := by
  rw [← reverse_cost x hc hij]
  exact count_image e j (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he l j,f l hl⟩)

lemma count_mixed {s : Finset (Fin d)} (e : Fin d × Fin 3 ≃ Fin m)
    (r : Fin d) (i j : Fin 3) (A B : Fin m → Prop) [DecidablePred A] [DecidablePred B]
    (t : ℕ) (f : ∀ l ∈ s, l ≠ r →
      ((e (l,i)).val < t ∧ A (e (l,i))) ∨ (t ≤ (e (l,j)).val ∧ B (e (l,j)))) :
    s.card + (before B t).card ≤ (before A t).card + 1 + (Finset.univ.filter B).card := by
  let P := Finset.univ.filter fun l => e (l,i) ∈ before A t
  let Q := (Finset.univ.filter B).filter fun u => ¬u.val < t
  let U := Finset.univ.filter fun l => e (l,j) ∈ Q
  have hp : P.card ≤ (before A t).card :=
    count_image e i (fun _ h => (Finset.mem_filter.mp h).2)
  have hu : U.card ≤ Q.card :=
    count_image e j (fun _ h => (Finset.mem_filter.mp h).2)
  have hs : s ⊆ insert r (P ∪ U) := by
    intro l hl
    by_cases hr : l = r
    · exact Finset.mem_insert.mpr (.inl hr)
    apply Finset.mem_insert_of_mem
    rcases f l hl hr with ⟨h,hA⟩|⟨h,hB⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hA⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩,h.not_gt⟩⟩)
  have hq : (before B t).card + Q.card = (Finset.univ.filter B).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter B) (fun u => u.val < t)
    simpa only [Q,before,Finset.filter_filter,and_comm] using h
  have ht := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  have hv := Finset.card_union_le P U
  omega

end IsoComm.Chart.Stair.Three
