import Proof.Word

/-!
# Least element of a pair row

The least word in a row has balanced x-exponents and its two colours in
decreasing order of height. This identifies the pivot in that row.
-/
noncomputable section
namespace IsoComm.Chart.Word
open MvPolynomial

variable {n r D : ℕ} {m q p : Word n r D} {i j : Fin n}

theorem row_eq (hq : q ∈ m.Row i j) : q.Row i j = m.Row i j := by
  ext p
  simp only [mem_row,SameRow] at *
  grind

theorem res_eq (F : Word n r D → MvPolynomial (Fin n) ℂ)
    (hq : q ∈ m.Row i j) : Res F q i j = Res F m i j := by
  rw [Res, row_eq hq, ← Res]

theorem height_step (h : m.x i < q.x i) : m.height i + n ≤ q.height i := by
  have := Nat.mul_le_mul_left n (show (m.x i).val + 1 ≤ (q.x i).val from h)
  rw [Nat.mul_add, mul_one] at this
  unfold height
  omega

theorem attack_order (h : m.attack i j) : i ≠ j :=
  m.pivot_ne (.inl h)

theorem attack_le (hq : q ∈ m.Row i j) (hp : m.attack i j) : m ≤ q := by
  refine le_of_not_gt ?_
  obtain ⟨h₁,h₂,h₃⟩ := hp
  obtain ⟨he,hs,hc⟩ := mem_row.mp hq
  intro hl
  rcases lt_iff.mp hl with ⟨a,ha,h⟩|⟨hx,a,ha,h⟩
  · have hb := height_x.mp ha
    by_cases e : a = i
    · subst a
      have f : m.x j < q.x j := by omega
      have := h j (height_strict f)
      have := height_step f
      omega
    by_cases e' : a = j
    · subst a
      have f : m.x i < q.x i := by omega
      have := h i (height_strict f)
      have := height_step f
      omega
    exact hb.ne (he a e e').1
  · rw [height_eq hx] at h
    by_cases e : a = i
    · subst a; omega
    by_cases e' : a = j
    · subst a
      have := h i h₁
      omega
    exact ha.ne (he a e e').2.symm

theorem Row.le (hq : q ∈ m.Row i j) (hp : m.Pivot i j) : m ≤ q := by
  rcases hp with hp|hp
  · exact attack_le hq hp
  · rw [row_comm] at hq
    exact attack_le hq hp

theorem pivot_unique (hq : q ∈ m.Row i j) (hp : m.Pivot i j) (hp' : q.Pivot i j) :
    m = q :=
  le_antisymm (Row.le hq hp) (Row.le (by rw [row_eq hq]; exact m.self_mem_row i j) hp')

lemma pivot_of_min (hij : m.height i < m.height j)
    (hmin : ∀ q ∈ m.Row i j, m ≤ q) : m.attack i j := by
  have hij' : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  refine ⟨hij,?_,?_⟩
  · by_contra! h
    have hx : m.x i < m.x j := by
      by_contra! e
      have := Nat.mul_le_mul_left n (show (m.x j).val ≤ (m.x i).val from e)
      unfold height at h
      omega
    let a : Fin (D+1) := ⟨(m.x i).val + 1,by omega⟩
    let b : Fin (D+1) := ⟨(m.x j).val - 1,by omega⟩
    let q : Word n r D := ⟨Function.update (Function.update m.x i a) j b,m.c⟩
    have hi : q.x i = a := by simp [q,hij']
    have hj : q.x j = b := by simp [q]
    have hz (k : Fin n) (h₁ : k ≠ i) (h₂ : k ≠ j) : q.x k = m.x k := by
      simp [q,h₁,h₂]
    have hq : q ∈ m.Row i j := by
      refine mem_row.mpr ⟨fun k h₁ h₂ => ⟨hz k h₁ h₂,rfl⟩,?_,Or.inl ⟨rfl,rfl⟩⟩
      rw [hi,hj]
      dsimp [a,b]
      omega
    apply not_lt_of_ge (hmin q hq)
    refine lt_iff.mpr (.inl ⟨j,height_x.mpr (by rw [hj,Fin.lt_def]; dsimp [b]; omega),?_⟩)
    intro k hk
    have hxk := height_x.mp hk
    by_cases e : k = i
    · subst k
      have he : q.height i = m.height i + n := by
        unfold height
        rw [hi]
        simp [a,mul_add]
        omega
      exact lt_of_le_of_ne (he.le.trans h) (fun eq => hij' (height_slot eq))
    by_cases f : k = j
    · subst k; rw [hj,Fin.lt_def] at hxk; dsimp [b] at hxk; omega
    exact absurd (hz k e f) hxk.ne'
  · by_contra! h
    let q : Word n r D := ⟨m.x,m.c ∘ Equiv.swap i j⟩
    have hq : q ∈ m.Row i j := by
      refine mem_row.mpr ⟨?_,rfl,Or.inr ⟨by simp [q],by simp [q]⟩⟩
      intro k h₁ h₂
      exact ⟨rfl,by simp [q,Equiv.swap_apply_of_ne_of_ne h₁ h₂]⟩
    apply not_lt_of_ge (hmin q hq)
    refine lt_iff.mpr (.inr ⟨rfl,i,by simpa [q] using h,?_⟩)
    intro k hk
    change m.height k < m.height i at hk
    have h₁ : k ≠ i := by rintro rfl; exact lt_irrefl _ hk
    have h₂ : k ≠ j := by rintro rfl; exact hij.not_gt hk
    exact (mem_row.mp hq).1 k h₁ h₂ |>.2

theorem exists_pivot (m : Word n r D) (hij : i ≠ j) : ∃ q ∈ m.Row i j, q.Pivot i j := by
  have hm : (m.Row i j).Nonempty := ⟨m,m.self_mem_row i j⟩
  let q := (m.Row i j).min' hm
  have hq : q ∈ m.Row i j := Finset.min'_mem _ _
  have hmin (p : Word n r D) (hp : p ∈ q.Row i j) : q ≤ p := by
    rw [row_eq hq] at hp
    exact Finset.min'_le _ _ hp
  refine ⟨q,hq,?_⟩
  rcases lt_or_gt_of_ne (show q.height i ≠ q.height j from fun e => hij (height_slot e))
    with h|h
  · exact Or.inl (pivot_of_min h hmin)
  · exact Or.inr (pivot_of_min h (by rw [row_comm]; exact hmin))

end IsoComm.Chart.Word
