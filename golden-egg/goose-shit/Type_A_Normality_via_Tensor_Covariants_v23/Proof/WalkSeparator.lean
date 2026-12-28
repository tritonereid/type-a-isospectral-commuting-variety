import Proof.WalkCut

/-!
# Separation by a product of linear tests

A lower path is removed either by a factor in the starting exponent or
by a single colour test at a marked step. Thus the separating product
has degree at most d minus the number of crossings.
-/

namespace IsoComm.Chart.Stair
variable {n r d : ℕ} {x z : Fin n → ℕ} {c g : Fin r → Fin n} {i j : Fin n}

lemma encoded_lt (a b : ℕ) (i j : Fin n) :
    n*a+i.val < n*b+j.val ↔ a < b ∨ a = b ∧ i < j := by
  rcases lt_trichotomy a b with h|rfl|h
  · have hh := Nat.mul_le_mul_left n (show a+1 ≤ b from h)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · simp
  have hh := Nat.mul_le_mul_left n (show b+1 ≤ a from h)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

namespace Separator

theorem starts_ne (x : Fin n → ℕ) (i j : Fin n) : x i ∉ starts x i j := by
  unfold starts
  split <;> simp

theorem starts_mem (hij : i < j) (he : z i + z j = x i + x j)
    (hl : initial z i j < initial x i j) : z i ∈ starts x i j := by
  unfold initial at hl
  unfold starts
  split
  · rw [max_eq_left (encoded_lt (x j) (x i) j i |>.mpr (.inl (by assumption))).le,
      max_lt_iff,encoded_lt,encoded_lt] at hl
    rw [Finset.mem_Ioo]
    omega
  · rw [max_eq_right (encoded_lt (x i) (x j) i j |>.mpr (by omega)).le,
      max_lt_iff,encoded_lt,encoded_lt] at hl
    rw [Finset.mem_Ioc]
    omega

lemma same_lesser (hci : degree c i = d) (hcj : degree c j = d)
    (hgi : degree g i = d) (hgj : degree g j = d)
    {t : ℕ} (hpre : ∀ k : Fin r, k.val < t → g k = c k)
    (hs : ∀ k ∈ marks x c i j t, g k = c k) (k : Fin r) :
    g k = lesser x i j ↔ c k = lesser x i j := by
  let a := lesser x i j
  have he : degree g a = degree c a := by
    unfold a lesser
    split <;> omega
  have hsub : (Finset.univ.filter fun u => c u = a) ⊆
      Finset.univ.filter fun u => g u = a := by
    intro u hu
    have hc := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases lt_or_ge u.val t with h|h
    · exact (hpre u h).trans hc
    exact (hs u (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h,hc⟩))).trans hc
  have he' := Finset.eq_of_subset_of_card_le hsub he.le
  have hm := (Finset.ext_iff.mp he'.symm) k
  simpa using hm

lemma earlier_forces (hij : i < j) {t : Fin r}
    (ht : g t = c t ∨ ((g t = i ∨ g t = j) ∧ (c t = i ∨ c t = j)))
    (hl : n*Ht x c t.val (g t)+(g t).val < n*Ht x c t.val (c t)+(c t).val) :
    marked x c i j t := by
  rw [encoded_lt] at hl
  rcases ht with he|⟨hg|hg,hc|hc⟩
  · simp [he] at hl
  all_goals rw [hg,hc] at hl
  · simp at hl
  · exact .inr ⟨hc,by omega⟩
  · exact .inl ⟨hc,by omega⟩
  · simp at hl

end Separator

open Separator

theorem separator (hij : i < j) (hi : degree c i = d) (hj : degree c j = d)
    (hc : 0 < cost x c i j) :
    ∃ (A : Finset ℕ) (S : Finset (Fin r)), A.card + S.card + cost x c i j ≤ d ∧
      x i ∉ A ∧ (∀ t ∈ S, c t = i ∨ c t = j) ∧
      ∀ (z : Fin n → ℕ) (g : Fin r → Fin n), degree g i = d → degree g j = d →
        z i + z j = x i + x j →
        (∀ t, g t = c t ∨ ((g t = i ∨ g t = j) ∧ (c t = i ∨ c t = j))) →
        z i ∉ A → (∀ t ∈ S, g t = c t) →
        (initial z i j < initial x i j ∨ (z i = x i ∧ ∃ t, (∀ u < t, g u = c u) ∧
          n*Ht x c t.val (g t)+(g t).val < n*Ht x c t.val (c t)+(c t).val)) → False := by
  obtain ⟨t,ht⟩ := exists_cut hij hi hj hc
  refine ⟨starts x i j,marks x c i j t,ht.count hij hi hj,starts_ne _ _ _,
    fun _ => marks_mem,?_⟩
  intro z g hgi hgj he hpair ha hs hl
  rcases hl with hl|⟨_,k,hpre,hl⟩
  · exact ha (starts_mem hij he hl)
  have hm := earlier_forces hij (hpair k) hl
  have hn : g k ≠ c k := by intro e; simp [e] at hl
  rcases lt_or_ge k.val t with hb|hb
  · exact hn (hs k (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hb,hm⟩)))
  have hsame := same_lesser hi hj hgi hgj (fun u hu => hpre u (by omega)) hs k
  unfold lesser at hsame
  have hk := hpair k
  split at hsame <;> grind

end IsoComm.Chart.Stair
