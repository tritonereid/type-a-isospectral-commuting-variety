import Proof.WordTriangle

/-!
# Compatibility on three slots

There are three possible obstructions. A triple with all its edges
pivoting has the total sum on the orbit as a common lift. For two
pivoting edges, row weights taken from either a colour threshold or
a single x-exponent provide the relation needed to glue the residues.
-/

noncomputable section
namespace IsoComm.Chart.Word

variable {n r D : ℕ} {m q : Word n r D} {a b c : Fin n}
variable {F : Word n r D → CRT.Ring n}

def TriFit (F : Word n r D → CRT.Ring n) (m : Word n r D) (a b c : Fin n) : Prop :=
  ∃ P, (m.Pivot a b → CRT.Fit (Res F m) P a b) ∧
    (m.Pivot a c → CRT.Fit (Res F m) P a c) ∧
    (m.Pivot b c → CRT.Fit (Res F m) P b c)

theorem TriFit.swap (h : TriFit F m a b c) : TriFit F m a c b := by
  obtain ⟨P,h₁,h₂,h₃⟩ := h
  exact ⟨P,h₂,h₁,fun hp => (CRT.fit_symm _ (res_comm F m) P b c).mp
    (h₃ ((m.pivot_comm b c).mpr hp))⟩

theorem TriFit.cycle (h : TriFit F m a b c) : TriFit F m b c a := by
  obtain ⟨P,h₁,h₂,h₃⟩ := h
  exact ⟨P,h₃,fun hp => (CRT.fit_symm _ (res_comm F m) P a b).mp
    (h₁ ((m.pivot_comm a b).mpr hp)),fun hp => (CRT.fit_symm _ (res_comm F m) P a c).mp
    (h₂ ((m.pivot_comm a c).mpr hp))⟩

theorem TriFit.two (hn : ¬m.Pivot b c) (hs : SolvedAbove m F)
    (hab : m.Pivot a b) (hac : m.Pivot a c) (hbc : b ≠ c)
    (h₁ : Stable (m.triangle a b c) a b)
    (h₂ : Stable (m.triangle a b c) a c)
    (h₃ : Stable (m.triangle a b c) b c)
    (w : Fin n → Word n r D → ℂ)
    (hc : ∀ l (p q : Word n r D), q.x l = p.x l → q.c l = p.c l → w l p = w l q)
    (hw : ∀ p ∈ m.triangle a b c, w a p + w b p + w c p = 0)
    (hi : w a m = 0) (hk : w c m ≠ 0)
    (hz : ∀ p ∈ m.triangle a b c, p < m → w a p = 0 ∧ w b p = 0 ∧ w c p = 0) :
    TriFit F m a b c := by
  obtain ⟨P,h,j⟩ := fit_two hs triangle_self hab hac hbc h₁ h₂ h₃ w hc hw hi hk hz
  exact ⟨P,fun _ => h,fun _ => j,fun e => (hn e).elim⟩

namespace Short
variable (h : Short m a b c)
include h

theorem all_three (hs : SolvedAbove m F)
    (hab : m.Pivot a b) (hac : m.Pivot a c) (hbc : m.Pivot b c) :
    TriFit F m a b c := by
  have ha := h.ab
  have hb := h.bc
  have ac := ha.trans hb
  have hh (q) (hq : q ∈ m.triangle a b c) : m ≤ q := by
    by_contra! hl
    have h₁ : m.c b ≤ m.c a := by unfold Pivot attack at hab; omega
    have h₂ : m.c c ≤ m.c b := by unfold Pivot attack at hbc; omega
    have := (h.transfer hq (h.only_transfer hq hl h₁ h₂)).1
    unfold Pivot attack at hac
    omega
  exact ⟨_,fun _ => fit_sum hs h.stab_ab triangle_self hab hh,
    fun _ => fit_sum hs h.stab_ac triangle_self hac hh,
    fun _ => fit_sum hs h.stab_bc triangle_self hbc hh⟩

theorem missing_bc (hs : SolvedAbove m F)
    (hab : m.Pivot a b) (hac : m.Pivot a c) (hn : ¬m.Pivot b c) :
    TriFit F m a b c := by
  have ha := h.ab
  have hb := h.bc
  have hc := h.cb
  have he : m.c b < m.c c := by unfold Pivot attack at hn; omega
  have he' : m.c c ≤ m.c a := by unfold Pivot attack at hac; omega
  have hspan : m.height c < m.height a + n := by unfold Pivot attack at hac; omega
  let w (i : Fin n) (p : Word n r D) : ℂ :=
    (tally (m.c b) (p.c i) : ℂ) - if i = c then 0 else 1
  refine TriFit.two hn hs hab hac h.nbc h.stab_ab h.stab_ac h.stab_bc w
    (by intro l p q _ e; simp [w,e]) ?_ ?_ ?_ ?_
  · intro p hp
    have tons := (mem_tri.mp hp).2.2 (m.c b)
    have he₂ : (tally (m.c b) (p.c a) : ℂ) + tally (m.c b) (p.c b) +
        tally (m.c b) (p.c c) = 1 + 0 + 1 := by
      conv_rhs at tons => simp only [tally, he, he.trans_le he', lt_self_iff_false, ↓reduceIte]
      exact_mod_cast tons
    simp only [w,h.nac,h.nbc,↓reduceIte]
    linear_combination he₂
  · simp [w,tally,h.nac,he.trans_le he']
  · simp [w,tally,he]
  · intro p hp hl
    have hca := (colour_top hp (he.le.trans he') he')
    have hh := h.only_colour hp hl hspan
    have he₁ : p.c a = m.c a := by omega
    have he₂ : m.c b < p.c b := by omega
    have tons := (mem_tri.mp hp).2.2 (m.c b)
    simp only [he₁,tally,he,he.trans_le he',he₂,lt_self_iff_false,↓reduceIte] at tons
    have hno : ¬m.c b < p.c c := by split at tons <;> omega
    simp [w,tally,h.nac,h.nbc,he₁,he.trans_le he',he₂,hno]

theorem missing_ab (hs : SolvedAbove m F)
    (hac : m.Pivot a c) (hbc : m.Pivot b c) (hn : ¬m.Pivot a b) :
    TriFit F m a b c := by
  have ha := h.ab
  have hb := h.bc
  have hc := h.ba
  have he : m.c a < m.c b := by unfold Pivot attack at hn; omega
  have he' : m.c c ≤ m.c a := by unfold Pivot attack at hac; omega
  have hspan : m.height c < m.height a + n := by unfold Pivot attack at hac; omega
  let w (i : Fin n) (p : Word n r D) : ℂ :=
    (tally (m.c a) (p.c i) : ℂ) - if i = a then 1 else 0
  have hw (p) (hp : p ∈ m.triangle a b c) : w c p + w a p + w b p = 0 := by
    have tons := (mem_tri.mp hp).2.2 (m.c a)
    have he₂ : (tally (m.c a) (p.c a) : ℂ) + tally (m.c a) (p.c b) +
        tally (m.c a) (p.c c) = 0 + 1 + 0 := by
      conv_rhs at tons => simp only [tally, he, he'.not_gt, lt_self_iff_false, ↓reduceIte]
      exact_mod_cast tons
    simp only [w,h.nac.symm,h.nab.symm,↓reduceIte]
    linear_combination he₂
  have hz (p) (hp : p ∈ m.triangle a b c) (hl : p < m) :
      w c p = 0 ∧ w a p = 0 ∧ w b p = 0 := by
    have hca : m.c a < p.c a := by
      rcases h.only_colour hp hl hspan with e|⟨e,g⟩
      · exact e
      exact absurd g (colour_top₂ hp e (he'.trans he.le)).not_gt
    have tons := (mem_tri.mp hp).2.2 (m.c a)
    simp only [tally,he,hca,he'.not_gt,lt_self_iff_false,↓reduceIte] at tons
    have hno : ¬m.c a < p.c b ∧ ¬m.c a < p.c c := by split_ifs at tons <;> omega
    simp [w,tally,h.nac.symm,h.nab.symm,hca,hno.1,hno.2]
  obtain ⟨P,h₁,h₂⟩ := fit_two hs triangle_self
    ((m.pivot_comm _ _).mp hac) ((m.pivot_comm _ _).mp hbc) h.nab
    h.stab_ac.symm h.stab_bc.symm h.stab_ab w
    (by intro l p q _ e; simp [w,e]) hw (by simp [w,tally,h.nac.symm,he'.not_gt])
    (by simp [w,tally,h.nab.symm,he]) hz
  exact ⟨P,fun e => (hn e).elim,fun _ => (CRT.fit_symm _ (res_comm F m) P c a).mp h₁,
    fun _ => (CRT.fit_symm _ (res_comm F m) P c b).mp h₂⟩

theorem missing_ac (hs : SolvedAbove m F)
    (hab : m.Pivot a b) (hbc : m.Pivot b c) (hn : ¬m.Pivot a c) :
    TriFit F m a b c := by
  have ha := h.ab
  have hb := h.bc
  have h₁ : m.c b ≤ m.c a := by unfold Pivot attack at hab; omega
  have h₂ : m.c c ≤ m.c b := by unfold Pivot attack at hbc; omega
  let w (i : Fin n) (p : Word n r D) : ℂ :=
    ((p.x i).val : ℂ) - (m.x i).val - if i = a then 1 else if i = c then -1 else 0
  have hw (p) (hp : p ∈ m.triangle a b c) : w b p + w a p + w c p = 0 := by
    have hx : ((p.x a).val : ℂ) + (p.x b).val + (p.x c).val =
        (m.x a).val + (m.x b).val + (m.x c).val := by exact_mod_cast (mem_tri.mp hp).2.1
    simp only [w,h.nab.symm,h.nac.symm,h.nbc,↓reduceIte]
    linear_combination hx
  have hz (p) (hp : p ∈ m.triangle a b c) (hl : p < m) :
      w b p = 0 ∧ w a p = 0 ∧ w c p = 0 := by
    obtain ⟨_,ea,eb,ec⟩ := h.transfer hp (h.only_transfer hp hl h₁ h₂)
    simp [w,h.nac.symm,h.nab.symm,h.nbc,ea,eb,ec]
  obtain ⟨P,h₃,h₄⟩ := fit_two hs triangle_self
    ((m.pivot_comm _ _).mp hab) hbc h.nac
    h.stab_ab.symm h.stab_bc h.stab_ac w
    (by intro l p q e _; simp [w,e]) hw (by simp [w,h.nab.symm,h.nbc])
    (by simp [w,h.nac.symm]) hz
  exact ⟨P,fun _ => (CRT.fit_symm _ (res_comm F m) P b a).mp h₃,
    fun e => (hn e).elim,fun _ => h₄⟩

end Short

theorem tri_sorted (hs : SolvedAbove m F)
    (ab : m.height a < m.height b) (bc : m.height b < m.height c) :
    TriFit F m a b c := by
  have long (hac : m.Pivot a c) : Short m a b c := by
    unfold Pivot attack at hac
    exact ⟨ab,bc,by omega,by omega⟩
  by_cases hac : m.Pivot a c
  · by_cases hab : m.Pivot a b
    · by_cases hbc : m.Pivot b c
      · exact (long hac).all_three hs hab hac hbc
      · exact (long hac).missing_bc hs hab hac hbc
    · by_cases hbc : m.Pivot b c
      · exact (long hac).missing_ab hs hac hbc hab
      · exact ⟨Res F m a c,fun e => (hab e).elim, by simp [CRT.Fit],fun e => (hbc e).elim⟩
  by_cases hab : m.Pivot a b
  · by_cases hbc : m.Pivot b c
    · have h : Short m a b c := by
        unfold Pivot attack at hab hbc
        exact ⟨ab,bc,by omega,by omega⟩
      exact h.missing_ac hs hab hbc hac
    · exact ⟨Res F m a b,by simp [CRT.Fit],fun e => (hac e).elim,fun e => (hbc e).elim⟩
  exact ⟨Res F m b c, fun e => (hab e).elim, fun e => (hac e).elim, by simp [CRT.Fit]⟩

theorem tri_fit (hs : SolvedAbove m F) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    TriFit F m a b c := by
  have hn {i j : Fin n} (h : i ≠ j) : m.height i ≠ m.height j := fun e => h (height_slot e)
  rcases (hn h₁).lt_or_gt with ab|ba
  · rcases (hn h₃).lt_or_gt with bc|cb
    · exact tri_sorted hs ab bc
    rcases (hn h₂).lt_or_gt with ac|ca
    · exact (tri_sorted hs ac cb).swap
    · exact (tri_sorted hs ca ab).cycle
  rcases (hn h₂).lt_or_gt with ac|ca
  · exact (tri_sorted hs ba ac).cycle.swap
  rcases (hn h₃).lt_or_gt with bc|cb
  · exact (tri_sorted hs bc ca).cycle.cycle
  · exact (tri_sorted hs cb ba).swap.cycle

end IsoComm.Chart.Word
