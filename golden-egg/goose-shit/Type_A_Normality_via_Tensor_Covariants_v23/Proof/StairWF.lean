import Proof.StairOrder
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card

/-!
# The polarized order has finite initial segments
-/

noncomputable section
namespace IsoComm.Chart.Stair
variable {n m : ℕ} {x y z : Fin n → ℕ} {g c f : Fin m → Fin n} {i j : Fin n}

lemma ht_lt : ht x i < ht y i ↔ x i < y i := by
  rw [ht,ht,Nat.add_lt_add_iff_right,Nat.mul_lt_mul_left (Nat.zero_lt_of_lt i.isLt)]

lemma ht_slot (h : ht x i = ht y j) : i = j := by
  have H := congrArg (· % n) h
  apply Fin.ext
  simpa [ht,Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using H

theorem Before.trans (h : Before x y) (g : Before y z) : Before x z := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,g⟩ := g
  rcases le_or_gt (ht y i) (ht z j) with hl|hl
  · refine ⟨j, ?_, ?_⟩
    · by_cases e : ht y j < ht x j
      · exact (h j e).trans_le hl
      · omega
    · intro k hk
      by_cases e : ht y k < ht x k
      · exact (h k e).trans_le hl
      · have := g k (by omega)
        omega
  · have he : ht y i ≤ ht z i := by
      by_contra! k
      exact hl.not_ge (g i k).le
    refine ⟨i, hi.trans_le he, ?_⟩
    intro k hk
    by_cases e : ht y k < ht x k
    · exact (h k e).trans_le he
    · have := g k (by omega)
      omega

lemma before_total (h : ¬Before x y) (g : ¬Before y x) : x = y := by
  by_contra hn
  let S := Finset.univ.filter fun i => x i ≠ y i
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hs⟩ := S.exists_max_image (fun i => max (ht x i) (ht y i)) hS
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with e|e
  · refine h ⟨i,ht_lt.mpr e,?_⟩
    intro j hj
    have hb := hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ht_lt.mp hj).ne'⟩)
    rw [max_eq_left hj.le,max_eq_right (ht_lt.mpr e).le] at hb
    exact lt_of_le_of_ne hb fun he => by obtain rfl := ht_slot he; exact hj.ne' he
  · refine g ⟨i,ht_lt.mpr e,?_⟩
    intro j hj
    have hb := hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ht_lt.mp hj).ne⟩)
    rw [max_eq_right hj.le,max_eq_left (ht_lt.mpr e).le] at hb
    exact lt_of_le_of_ne hb fun he => by obtain rfl := ht_slot he; exact hj.ne' he

lemma ht_pre (x : Fin n → ℕ) {t : Fin m} (he : ∀ u<t, g u = c u) :
    Ht x g t.val = Ht x c t.val := by
  funext i
  unfold Ht
  congr 2
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_right fun ha => by rw [he a ha]

lemma Earlier.trans (h : Earlier x g f) (k : Earlier x f c) : Earlier x g c := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := k
  rcases lt_trichotomy a b with e|e|e
  · refine ⟨a,fun u hu => (ha u hu).trans (hb u (hu.trans e)),?_⟩
    rw [ht_pre x (fun u hu => hb u (hu.trans e)),hb a e] at h₁
    exact h₁
  · subst b
    rw [ht_pre x hb] at h₁
    exact ⟨a,fun u hu => (ha u hu).trans (hb u hu),h₁.trans h₂⟩
  · refine ⟨b,fun u hu => (ha u (hu.trans e)).trans (hb u hu),?_⟩
    rw [ha b e]
    exact h₂

lemma earlier_total (h : ¬Earlier x g c) (k : ¬Earlier x c g) : g = c := by
  by_contra hn
  let S := Finset.univ.filter fun t => g t ≠ c t
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let t := S.min' hS
  have hne : g t ≠ c t := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have he : ∀ u<t, g u = c u := fun u hu => by_contra fun hh =>
    hu.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  rcases lt_trichotomy (ht (Ht x c t.val) (g t)) (ht (Ht x c t.val) (c t)) with e|e|e
  · exact h ⟨t,he,e⟩
  · exact hne (ht_slot e)
  · exact k ⟨t,fun u hu => (he u hu).symm,by rw [ht_pre x he]; exact e⟩

theorem Lower.trans {a b c : Idx n m} (h : Lower a b) (k : Lower b c) : Lower a c := by
  rcases h with h|⟨he,h⟩ <;> rcases k with k|⟨ke,k⟩
  · exact .inl (h.trans k)
  · exact .inl (ke ▸ h)
  · left; rw [he];exact k
  · rw [ke] at h; exact .inr ⟨he.trans ke,h.trans k⟩

instance : IsStrictTotalOrder (Idx n m) Lower where
  trichotomous := by
    intro a b h k
    have he : a.1 = b.1 := before_total (fun e => h (.inl e)) (fun e => k (.inl e))
    exact Prod.ext he (earlier_total (x := b.1) (fun e => h (.inr ⟨he,e⟩))
      (fun e => k (.inr ⟨he.symm,by rw [he]; exact e⟩)))
  irrefl a := by simp [Lower,Before,Earlier]
  trans _ _ _ := Lower.trans

private theorem max_sto {α : Type} (R : α → α → Prop) [IsStrictTotalOrder α R]
    {S : Finset α} (hs : S.Nonempty) : ∃ a ∈ S, ∀ z ∈ S, z ≠ a → R z a := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO R
  exact ⟨S.max' hs,S.max'_mem hs,fun z hz he => (S.le_max' z hz).lt_of_ne he⟩

theorem largest {S : Finset (Idx n m)} (hs : S.Nonempty) :
    ∃ a ∈ S, ∀ z ∈ S, z ≠ a → Lower z a := max_sto _ hs

lemma lower_finite (a : Idx n m) : {z | Lower z a}.Finite := by
  let M := Finset.univ.sup (ht a.1)
  have hm (i : Fin n) : ht a.1 i ≤ M := Finset.le_sup (f := ht a.1) (Finset.mem_univ _)
  have hf := (Set.Finite.pi (t := fun _ : Fin n => Set.Iic M) (fun _ => Set.finite_Iic M)).prod
    (Set.finite_univ (α := Fin m → Fin n))
  apply hf.subset
  intro b hb
  refine ⟨fun i _ => ?_,Set.mem_univ _⟩
  have hbi : b.1 i ≤ ht b.1 i :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)).trans (Nat.le_add_right _ _)
  refine hbi.trans ?_
  change ht b.1 i ≤ M
  rcases show Lower b a from hb with ⟨k,_,hk⟩|⟨he,_⟩
  · rcases le_or_gt (ht b.1 i) (ht a.1 i) with h|h
    · exact h.trans (hm i)
    · exact (hk i h).le.trans (hm k)
  rw [he]; exact hm i

theorem lower_wf (n m : ℕ) : WellFounded (Lower (n := n) (m := m)) := by
  refine Subrelation.wf ?_ (measure (fun a : Idx n m => {b | Lower b a}.ncard)).wf
  intro a b h
  apply Set.ncard_lt_ncard _ (lower_finite b)
  exact ⟨fun _ he => Lower.trans he h,fun he => (irrefl (r := Lower) a) (he h)⟩

end IsoComm.Chart.Stair
