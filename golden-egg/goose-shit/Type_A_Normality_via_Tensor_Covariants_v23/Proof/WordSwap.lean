import Proof.WordCompat

/-!
# Swapping the first two letters

Use the larger of a word and its transpose as the index of their orbit.
A pivoting move off the first pair strictly increases this index. On the
first pair it increases weakly, with equality only within the same orbit.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ}

def flip (n : ℕ) : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1
def sw (m : Word (n+2) r D) : Word (n+2) r D := ⟨m.x ∘ flip n, m.c ∘ flip n⟩
def orbit (m : Word (n+2) r D) := max m m.sw

@[simp] theorem flip_zero : flip n 0 = 1 := Equiv.swap_apply_left ..
@[simp] theorem flip_one : flip n 1 = 0 := Equiv.swap_apply_right ..
@[simp] theorem flip_flip (i : Fin (n+2)) : flip n (flip n i) = i :=
  Equiv.swap_apply_self ..
theorem flip_of_ne {i : Fin (n+2)} (h : i ≠ 0) (k : i ≠ 1) :
    flip n i = i := Equiv.swap_apply_of_ne_of_ne h k

@[simp] theorem sw_x (m : Word (n+2) r D) (i : Fin (n+2)) : m.sw.x i = m.x (flip n i) := rfl
@[simp] theorem sw_c (m : Word (n+2) r D) (i : Fin (n+2)) : m.sw.c i = m.c (flip n i) := rfl
@[simp] theorem sw_sw (m : Word (n+2) r D) : m.sw.sw = m := by
  apply Word.ext <;> funext i <;> simp
@[simp] theorem orbit_sw (m : Word (n+2) r D) : m.sw.orbit = m.orbit := by
  simp [orbit,max_comm]
theorem le_orbit (m : Word (n+2) r D) : m ≤ m.orbit := le_max_left ..
theorem sw_le_orbit (m : Word (n+2) r D) : m.sw ≤ m.orbit := le_max_right ..

variable {m q : Word (n+2) r D} {i j : Fin (n+2)}

theorem orbit_eq_iff : q.orbit = m.orbit ↔ q = m ∨ q = m.sw := by
  constructor
  · intro h
    unfold orbit at h
    rcases max_choice q q.sw with e|e <;> rcases max_choice m m.sw with f|f <;>
      rw [e,f] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [← h,sw_sw])
    · exact Or.inl (by rw [← sw_sw q,h,sw_sw])
  rintro (rfl|rfl) <;> simp

def Outside (i j : Fin (n+2)) := (i ≠ 0 ∨ j ≠ 1) ∧ (i ≠ 1 ∨ j ≠ 0)

theorem Outside.symm (h : Outside i j) : Outside j i := ⟨h.2.symm,h.1.symm⟩

theorem Outside.flip_lt (h : Outside i j) : flip n i < flip n j ↔ i < j := by
  unfold Outside at h
  have hi : flip n i = if i = 0 then 1 else if i = 1 then 0 else i := rfl
  have hj : flip n j = if j = 0 then 1 else if j = 1 then 0 else j := rfl
  rw [hi,hj]
  clear hi hj
  have h0 : (0 : Fin (n+2)).val = 0 := rfl
  have h1 : (1 : Fin (n+2)).val = 1 := rfl
  split_ifs <;> omega


theorem height_iff (m : Word (n+2) r D) (i j) :
    m.height i < m.height j ↔ m.x i < m.x j ∨ m.x i = m.x j ∧ i < j := by
  rcases lt_trichotomy (m.x i) (m.x j) with h|h|h
  · exact iff_of_true (height_strict h) (.inl h)
  · simp [height,h]
  · exact iff_of_false (height_strict h).not_gt (by simp [h.not_gt,h.ne'])

theorem short_iff (m : Word (n+2) r D) (i j) :
    m.height j < m.height i + (n+2) ↔
      m.x j ≤ m.x i ∨ (m.x j).val = (m.x i).val + 1 ∧ j < i := by
  rcases le_or_gt (m.x j) (m.x i) with h|h
  · have hn := Nat.mul_le_mul_left (n+2) (show (m.x j).val ≤ (m.x i).val from h)
    unfold height
    exact iff_of_true (by omega) (.inl h)
  by_cases hx : (m.x j).val = (m.x i).val + 1
  · simp [height,hx,mul_add,h.not_ge]
    omega
  have hn := Nat.mul_le_mul_left (n+2) (show (m.x i).val + 2 ≤ (m.x j).val by omega)
  rw [Nat.mul_add,mul_two] at hn
  unfold height
  omega

theorem Outside.sw_attack (h : Outside i j) :
    m.sw.attack (flip n i) (flip n j) ↔ m.attack i j := by
  simp only [attack,height_iff,short_iff,sw_x,sw_c,flip_flip,h.flip_lt,h.symm.flip_lt]

theorem Outside.sw_pivot (h : Outside i j) :
    m.sw.Pivot (flip n i) (flip n j) ↔ m.Pivot i j := by
  rw [Pivot,h.sw_attack,h.symm.sw_attack]; rfl

theorem sw_row (hq : q ∈ m.Row i j) : q.sw ∈ m.sw.Row (flip n i) (flip n j) := by
  obtain ⟨he,hx,hc⟩ := mem_row.mp hq
  simp only [mem_row,SameRow,sw_x,sw_c,flip_flip]
  refine ⟨?_,hx,hc⟩
  intro k h₁ h₂
  refine he _ ?_ ?_
  · intro h; exact h₁ (by rw [←h,flip_flip])
  · intro h; exact h₂ (by rw [←h,flip_flip])

theorem Outside.orbit_lt (h : Outside i j) (hp : m.Pivot i j)
    (hq : q ∈ m.Row i j) (hne : m ≠ q) : m.orbit < q.orbit := by
  have h₁ := lt_of_le_of_ne (Row.le hq hp) hne
  have h₂ := lt_of_le_of_ne (Row.le (sw_row hq) (h.sw_pivot.mpr hp))
    (fun e => hne (by rw [←sw_sw m,e,sw_sw]))
  exact max_lt (h₁.trans_le q.le_orbit) (h₂.trans_le q.sw_le_orbit)


theorem first_lt : (0 : Fin (n+2)) < 1 := by change (0:ℕ) < 1; exact Nat.zero_lt_one

theorem pivot_first :
    m.Pivot 0 1 ↔ m.x 0 = m.x 1 ∧ m.c 1 ≤ m.c 0 ∨
      (m.x 0).val = (m.x 1).val + 1 ∧ m.c 0 ≤ m.c 1 := by
  simp [Pivot,attack,height_iff,short_iff,first_lt.not_gt]
  omega

@[simp] theorem sw_mem (m : Word (n+2) r D) : m.sw ∈ m.Row 0 1 := by
  simp only [mem_row,SameRow,sw_x,sw_c,flip_zero,flip_one]
  refine ⟨?_,add_comm ..,Or.inr ⟨trivial,trivial⟩⟩
  intro i h k
  rw [flip_of_ne h k]
  exact ⟨rfl,rfl⟩

theorem sw_mem' (hq : q ∈ m.Row 0 1) : q.sw ∈ m.Row 0 1 := by
  rw [← row_eq hq]
  exact q.sw_mem

theorem orbit_first_aux (hp : m.Pivot 0 1)
    (hq : q ∈ m.Row 0 1) (hx : q.x 0 ≤ q.x 1) : m.orbit ≤ q.orbit := by
  apply max_le ((Row.le hq hp).trans q.le_orbit)
  obtain ⟨he,hs,hc⟩ := mem_row.mp hq
  rw [pivot_first] at hp
  have h01 : m.x 1 ≤ m.x 0 := by omega
  have ha : m.sw.height 0 < m.sw.height 1 := by
    simp [height_iff]
    omega
  by_cases h : m.x 0 < q.x 1
  · have ht : m.sw.height 1 < q.height 1 := height_strict (by simp [h])
    apply le_trans _ q.le_orbit
    apply le_of_lt
    refine lt_iff.mpr (.inl ⟨1,ht,?_⟩)
    intro k hk
    by_cases hk₀ : k = 0
    · rw [hk₀]; exact ha.trans ht
    by_cases hk₁ : k = 1
    · rw [hk₁]; exact ht
    exact absurd (by rw [sw_x,flip_of_ne hk₀ hk₁]; exact (he k hk₀ hk₁).1 :
      q.x k = m.sw.x k) (height_x.mp hk).ne
  have e₀ : q.x 0 = m.x 1 := by omega
  have e₁ : q.x 1 = m.x 0 := by omega
  have ex : m.sw.x = q.x := by
    funext k
    by_cases hk₀ : k = 0
    · simp [hk₀,e₀]
    by_cases hk₁ : k = 1
    · simp [hk₁,e₁]
    simp [flip_of_ne hk₀ hk₁,(he k hk₀ hk₁).1]
  have ec (h₀ : q.c 0 = m.c 1) (h₁ : q.c 1 = m.c 0) : m.sw = q := by
    apply Word.ext ex
    funext k
    by_cases hk₀ : k = 0
    · simp [hk₀,h₀]
    by_cases hk₁ : k = 1
    · simp [hk₁,h₁]
    simp [flip_of_ne hk₀ hk₁,(he k hk₀ hk₁).2]
  rcases hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rcases hp with ⟨h,_⟩|⟨_,h⟩
    · have eq : m = q := by
        apply Word.ext <;> funext k
        · by_cases hk₀ : k = 0
          · simp [hk₀,e₀,h]
          by_cases hk₁ : k = 1
          · simp [hk₁,e₁,h]
          exact (he k hk₀ hk₁).1.symm
        · by_cases hk₀ : k = 0
          · simp [hk₀,h₀]
          by_cases hk₁ : k = 1
          · simp [hk₁,h₁]
          exact (he k hk₀ hk₁).2.symm
      rw [eq]
      exact q.sw_le_orbit
    rcases h.eq_or_lt with h|h
    · rw [ec (h₀.trans h) (h₁.trans h.symm)]; exact q.le_orbit
    apply le_trans _ q.le_orbit
    apply le_of_lt
    refine lt_iff.mpr (.inr ⟨ex,0,by simp [h₀,h],?_⟩)
    intro k hk
    have hk₀ : k ≠ 0 := by rintro rfl; exact lt_irrefl _ hk
    have hk₁ : k ≠ 1 := by rintro rfl; exact ha.not_gt hk
    simp [flip_of_ne hk₀ hk₁,(he k hk₀ hk₁).2]
  · rw [ec h₀ h₁]; exact q.le_orbit


theorem orbit_first (hp : m.Pivot 0 1)
    (hq : q ∈ m.Row 0 1) : m.orbit ≤ q.orbit := by
  rcases le_total (q.x 0) (q.x 1) with h|h
  · exact orbit_first_aux hp hq h
  rw [← orbit_sw q]
  exact orbit_first_aux hp (sw_mem' hq) (by simpa using h)

theorem orbit_le (hp : m.Pivot i j)
    (hq : q ∈ m.Row i j) : m.orbit ≤ q.orbit := by
  by_cases ho : Outside i j
  · by_cases h : m = q
    · rw [h]
    exact (ho.orbit_lt hp hq h).le
  have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by unfold Outside at ho; tauto
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact orbit_first hp hq
  rw [row_comm] at hq
  exact orbit_first ((m.pivot_comm _ _).mp hp) hq

theorem first_zero (hp : m.Pivot i j) (hq : q ∈ m.Row i j)
    (h : m.x 0 = 0) : q.x 0 = 0 := by
  suffices aux : ∀ i j, m.Pivot i j → q ∈ m.Row i j → i = 0 → q.x 0 = 0 by
    by_cases hi : i = 0
    · exact aux i j hp hq hi
    by_cases hj : j = 0
    · rw [row_comm] at hq
      exact aux j i ((m.pivot_comm _ _).mp hp) hq hj
    exact ((mem_row.mp hq).1 0 (Ne.symm hi) (Ne.symm hj)).1.trans h
  rintro _ k hk hq rfl
  have hs := (mem_row.mp hq).2.1
  simp [h,Pivot,attack,height_iff,short_iff] at hk hs
  rw [hk.2.1] at hs
  exact Fin.ext (show (q.x 0).val = 0 by simpa using (Nat.add_eq_zero_iff.mp hs).1)

end IsoComm.Chart.Word

