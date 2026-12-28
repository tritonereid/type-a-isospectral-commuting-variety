import Proof.WordMoment

/-!
# The three-slot orbit

Within three slots keep the sum of the x-exponents and the multiset
of colours fixed. At a word with two pivot edges both successive
height gaps are smaller than the number of slots. Any smaller word
in the same orbit therefore either keeps all x-exponents, or moves
one unit from the highest to the lowest of the three heights.
-/

noncomputable section
namespace IsoComm.Chart.Word
open scoped Classical

variable {n r D : ℕ} (m : Word n r D) (a b c : Fin n)

def tally (t u : Fin r) := if t < u then 1 else (0 : ℕ)

def triangle : Finset (Word n r D) := Finset.univ.filter fun q =>
  (∀ k, k ≠ a → k ≠ b → k ≠ c → q.x k = m.x k ∧ q.c k = m.c k) ∧
    (q.x a).val + (q.x b).val + (q.x c).val =
      (m.x a).val + (m.x b).val + (m.x c).val ∧
    ∀ t, tally t (q.c a) + tally t (q.c b) + tally t (q.c c) =
      tally t (m.c a) + tally t (m.c b) + tally t (m.c c)

variable {m a b c} {q : Word n r D}

theorem mem_tri : q ∈ m.triangle a b c ↔
    (∀ k, k ≠ a → k ≠ b → k ≠ c → q.x k = m.x k ∧ q.c k = m.c k) ∧
    (q.x a).val + (q.x b).val + (q.x c).val =
      (m.x a).val + (m.x b).val + (m.x c).val ∧
    ∀ t, tally t (q.c a) + tally t (q.c b) + tally t (q.c c) =
      tally t (m.c a) + tally t (m.c b) + tally t (m.c c) := by simp [triangle]

@[simp] theorem triangle_self : m ∈ m.triangle a b c := by simp [triangle]

theorem triangle_swap : m.triangle a b c = m.triangle a c b := by
  ext q
  simp only [mem_tri,add_right_comm (↑(q.x a) : ℕ) ((q.x b).val),
    add_right_comm (↑(m.x a) : ℕ) ((m.x b).val),
    add_right_comm (tally _ (q.c a)) (tally _ (q.c b)),
    add_right_comm (tally _ (m.c a)) (tally _ (m.c b))]
  grind

theorem triangle_shift : m.triangle a b c = m.triangle b c a := by
  ext q
  simp only [mem_tri]
  constructor <;> rintro ⟨h,g,f⟩
  · exact ⟨fun k u v w => h k w u v,by omega,fun t => by have := f t; omega⟩
  · exact ⟨fun k u v w => h k v w u,by omega,fun t => by have := f t; omega⟩

theorem triangle_stable (hac : a ≠ c) (hbc : b ≠ c) :
    Stable (m.triangle a b c) a b := by
  intro p hp q hq
  obtain ⟨he,hx,hc⟩ := mem_tri.mp hp
  obtain ⟨he',hx',hc'⟩ := mem_row.mp hq
  obtain ⟨hxc,hcc⟩ := he' c hac.symm hbc.symm
  apply mem_tri.mpr
  refine ⟨?_,by rw [hx',hxc,hx],?_⟩
  · intro k u v w
    exact ⟨(he' k u v).1.trans (he k u v w).1,(he' k u v).2.trans (he k u v w).2⟩
  · intro t
    rw [hcc, ← hc]
    rcases hc' with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
    omega

structure Short (m : Word n r D) (a b c : Fin n) : Prop where
  ab : m.height a < m.height b
  bc : m.height b < m.height c
  ba : m.height b < m.height a + n
  cb : m.height c < m.height b + n

namespace Short
variable (h : Short m a b c)
include h

theorem nab : a ≠ b := by rintro rfl; exact (lt_irrefl _) h.ab
theorem nbc : b ≠ c := by rintro rfl; exact (lt_irrefl _) h.bc
theorem nac : a ≠ c := by rintro rfl; exact (lt_irrefl _) (h.ab.trans h.bc)

theorem stab_ab : Stable (m.triangle a b c) a b := triangle_stable h.nac h.nbc

theorem stab_ac : Stable (m.triangle a b c) a c := by
  rw [triangle_swap]
  exact triangle_stable h.nab h.nbc.symm

theorem stab_bc : Stable (m.triangle a b c) b c := by
  rw [triangle_shift]
  exact triangle_stable h.nab.symm h.nac.symm

theorem transfer (hq : q ∈ m.triangle a b c) (hl : q.LowerX m) :
    m.height a + n < m.height c ∧
    (q.x a).val = (m.x a).val + 1 ∧ q.x b = m.x b ∧ (m.x c).val = (q.x c).val + 1 := by
  obtain ⟨he,hx,_⟩ := mem_tri.mp hq
  obtain ⟨k,hk,hd⟩ := hl
  have hkm := height_x.mp hk
  have hk' : k = a ∨ k = b ∨ k = c := by
    by_contra! e
    exact hkm.ne (he k e.1 e.2.1 e.2.2).1
  have ha := h.ab
  have hb := h.bc
  have hu := h.ba
  have hv := h.cb
  have hmax : m.height k ≤ m.height c := by rcases hk' with rfl|rfl|rfl <;> omega
  have eb : q.x b ≤ m.x b := by
    by_contra! e
    have h1 := hd b (height_strict e)
    have h2 := height_step e
    omega
  have ec : q.x c ≤ m.x c := by
    by_contra! e
    have := hd c (height_strict e)
    have := height_strict e
    omega
  have ea : m.x a < q.x a := by
    rcases hk' with rfl|rfl|rfl <;> omega
  have h1 := hd a (height_strict ea)
  have h2 := height_step ea
  have e : k = c := by rcases hk' with h'|h'|h' <;> subst k <;> omega
  subst k
  have h3 : (q.x a).val < (m.x a).val + 2 := by
    by_contra! hn
    have hh : m.height a + n + n ≤ q.height a := by
      have := Nat.mul_le_mul_left n hn
      rw [Nat.mul_add,mul_two] at this
      unfold height
      omega
    omega
  omega

theorem colour_lex (hq : q ∈ m.triangle a b c) (hx : q.x = m.x) (hl : q.LowerC m) :
    m.c a < q.c a ∨ (m.c a = q.c a ∧ m.c b < q.c b) := by
  obtain ⟨i,hc,he⟩ := hl
  rw [height_eq hx] at he
  by_cases ea : i = a
  · subst i; exact Or.inl hc
  by_cases eb : i = b
  · subst i; exact Or.inr ⟨(he _ h.ab).symm,hc⟩
  by_cases ec : i = c
  · subst i
    have hz := (mem_tri.mp hq).2.2 (m.c c)
    rw [he a (h.ab.trans h.bc),he b h.bc] at hz
    simp [tally,hc] at hz
  exact absurd ((mem_tri.mp hq).1 i ea eb ec).2 hc.ne'

omit h in
theorem colour_top (hq : q ∈ m.triangle a b c) (h₁ : m.c b ≤ m.c a)
    (h₂ : m.c c ≤ m.c a) : q.c a ≤ m.c a := by
  by_contra! h'
  have e := (mem_tri.mp hq).2.2 (m.c a)
  simp only [tally,h',h₁.not_gt,h₂.not_gt,lt_self_iff_false,↓reduceIte] at e
  omega

omit h in
theorem colour_top₂ (hq : q ∈ m.triangle a b c) (he : m.c a = q.c a)
    (h₁ : m.c c ≤ m.c b) : q.c b ≤ m.c b := by
  by_contra! h'
  have e := (mem_tri.mp hq).2.2 (m.c b)
  rw [←he] at e
  simp only [tally,h',h₁.not_gt,lt_self_iff_false,↓reduceIte] at e
  omega

theorem only_transfer (hq : q ∈ m.triangle a b c) (hl : q < m)
    (hab : m.c b ≤ m.c a) (hbc : m.c c ≤ m.c b) : q.LowerX m := by
  rcases lt_iff.mp hl with h'|⟨hx,h'⟩
  · exact h'
  rcases h.colour_lex hq hx h' with hu|⟨he,hu⟩
  · exact absurd hu (colour_top hq hab (hbc.trans hab)).not_gt
  · exact absurd hu (colour_top₂ hq he hbc).not_gt

theorem only_colour (hq : q ∈ m.triangle a b c) (hl : q < m)
    (hac : m.height c < m.height a + n) :
    m.c a < q.c a ∨ (m.c a = q.c a ∧ m.c b < q.c b) := by
  rcases lt_iff.mp hl with h'|⟨hx,h'⟩
  · exact absurd (h.transfer hq h').1 hac.not_gt
  exact h.colour_lex hq hx h'

end Short

end IsoComm.Chart.Word
