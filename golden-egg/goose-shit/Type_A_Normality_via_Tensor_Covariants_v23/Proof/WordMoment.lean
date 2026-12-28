import Proof.WordRow
import Proof.CRT

/-!
# Compatibility through weighted sums on rows

A set of words stable under one pair decomposes as a disjoint union
of rows indexed by their least elements. A function constant on each
row therefore gives a linear combination of the row congruences.
-/

noncomputable section
open MvPolynomial
open scoped Classical
namespace IsoComm.Chart.Word

variable {n r D : ℕ} {m q : Word n r D} {i j : Fin n}
variable {T : Finset (Word n r D)} {F : Word n r D → CRT.Ring n}

def Stable (T : Finset (Word n r D)) (i j : Fin n) : Prop :=
  ∀ p ∈ T, ∀ q ∈ p.Row i j, q ∈ T

theorem Stable.symm (h : Stable T i j) : Stable T j i := by
  intro p hp q hq
  rw [row_comm] at hq
  exact h p hp q hq

def moment (F : Word n r D → CRT.Ring n) (T : Finset (Word n r D))
    (w : Word n r D → ℂ) : CRT.Ring n :=
  ∑ p ∈ T, C (w p) * F p

theorem split_moment (hij : i ≠ j) (hT : Stable T i j)
    (F : Word n r D → CRT.Ring n) (w : Word n r D → ℂ)
    (hw : ∀ p q : Word n r D, q ∈ p.Row i j → w p = w q) :
    moment F T w = ∑ p ∈ T, (if p.Pivot i j then C (w p) * Res F p i j else 0) := by
  classical
  let U := T.filter fun m => m.Pivot i j
  let row (p : Word n r D) := p.Row i j
  have hsub : U.biUnion row = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hp
      exact hT q (Finset.mem_filter.mp hq).1 p hp
    · intro hp
      obtain ⟨q,hq,hpivot⟩ := p.exists_pivot hij
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
        ⟨hT p hp q hq,hpivot⟩,by change p ∈ q.Row i j; rw [row_eq hq]; exact p.self_mem_row i j⟩
  have hd : (U : Set (Word n r D)).PairwiseDisjoint row := by
    intro p hp q hq hne
    refine Finset.disjoint_left.mpr fun v hv hv' => hne ?_
    have hh : q ∈ p.Row i j := by
      rw [← row_eq (show v ∈ p.Row i j from hv),row_eq (show v ∈ q.Row i j from hv')]
      exact q.self_mem_row i j
    exact pivot_unique hh (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  rw [← Finset.sum_filter]
  unfold moment
  conv_lhs => rw [← hsub, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Res, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [hw p q hq]

def SolvedAbove (m : Word n r D) (F : Word n r D → CRT.Ring n) :=
  ∀ p, m < p → ∀ i j, p.Pivot i j → (X j - X i) ∣ Res F p i j

theorem dvd_moment (hij : i ≠ j) (hs : SolvedAbove m F) (hT : Stable T i j)
    (hm : m ∈ T) (w : Word n r D → ℂ)
    (hw : ∀ p q : Word n r D, q ∈ p.Row i j → w p = w q)
    (hp : m.Pivot i j ∨ w m = 0)
    (hz : ∀ p ∈ T, p < m → w p = 0) :
    (X j - X i) ∣ moment F T w - C (w m) * Res F m i j := by
  rw [split_moment hij hT F w hw, ← Finset.add_sum_erase _ _ hm]
  have he : (if m.Pivot i j then C (w m) * Res F m i j else 0) =
      C (w m) * Res F m i j := by rcases hp with h|h <;> simp [h]
  rw [he,add_sub_cancel_left]
  refine Finset.dvd_sum fun p hq => ?_
  obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
  rcases hne.lt_or_gt with h|h
  · simp [hz p hq h]
  by_cases hp : p.Pivot i j
  · rw [ite_eq_left hp]
    exact dvd_mul_of_dvd_right (hs p h i j hp) _
  · rw [ite_eq_right hp]
    exact dvd_zero _

theorem fit_sum (hs : SolvedAbove m F) (hT : Stable T i j)
    (hm : m ∈ T) (hp : m.Pivot i j) (hl : ∀ p ∈ T, m ≤ p) :
    CRT.Fit (Res F m) (∑ p ∈ T, F p) i j := by
  simpa only [CRT.Fit,moment,map_one,one_mul] using
    dvd_moment (m.pivot_ne hp) hs hT hm (fun _ => 1)
      (fun _ _ _ => rfl) (.inl hp) (fun p hq h => (h.not_ge (hl p hq)).elim)

/-- A weight on the omitted slot gives a syzygy among the three
row constraints whenever its three values sum to zero on each word. -/
theorem fit_two (hs : SolvedAbove m F) (hm : m ∈ T)
    {k : Fin n} (hp : m.Pivot i j) (hq : m.Pivot i k) (hjk : j ≠ k)
    (h₁ : Stable T i j) (h₂ : Stable T i k) (h₃ : Stable T j k)
    (w : Fin n → Word n r D → ℂ)
    (hc : ∀ l (p q : Word n r D), q.x l = p.x l → q.c l = p.c l → w l p = w l q)
    (hw : ∀ p ∈ T, w i p + w j p + w k p = 0)
    (hi : w i m = 0) (hk : w k m ≠ 0)
    (hz : ∀ p ∈ T, p < m → w i p = 0 ∧ w j p = 0 ∧ w k p = 0) :
    ∃ P, CRT.Fit (Res F m) P i j ∧ CRT.Fit (Res F m) P i k := by
  let A := moment F T (w k)
  let B := moment F T (w j)
  let E := moment F T (w i)
  have hsum : E + B + A = 0 := by
    unfold E B A moment
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p h
    rw [← add_mul, ← add_mul, ← map_add, ← map_add, hw p h, map_zero,zero_mul]
  have e : w j m = -w k m := by
    have := hw m hm
    rw [hi,zero_add] at this
    exact eq_neg_of_add_eq_zero_left this
  have hij := m.pivot_ne hp
  have hik := m.pivot_ne hq
  have hA := dvd_moment hij hs h₁ hm (w k) (fun p q h => by
    obtain ⟨a,b⟩ := (mem_row.mp h).1 k hik.symm hjk.symm
    exact hc k p q a b) (.inl hp) (fun p h l => (hz p h l).2.2)
  have hB := dvd_moment hik hs h₂ hm (w j) (fun p q h => by
    obtain ⟨a,b⟩ := (mem_row.mp h).1 j hij.symm hjk
    exact hc j p q a b) (.inl hq) (fun p h l => (hz p h l).2.1)
  have hE := dvd_moment hjk hs h₃ hm (w i) (fun p q h => by
    obtain ⟨a,b⟩ := (mem_row.mp h).1 i hij hik
    exact hc i p q a b) (.inr hi) (fun p h l => (hz p h l).1)
  rw [hi,map_zero,zero_mul,sub_zero] at hE
  rw [e,map_neg] at hB
  obtain ⟨R,hR⟩ := hE
  change E = _ at hR
  have hbase : A - (X j - X i) * R = -B - (X k - X i) * R := by
    rw [show A = -(E+B) from eq_neg_of_add_eq_zero_right hsum, hR]
    ring
  let z := C (σ := Fin n) (w k m)
  let z' := C (σ := Fin n) (w k m)⁻¹
  have hz' : z' * z = 1 := by rw [show z' = _ from rfl, show z = _ from rfl,
    ← map_mul, inv_mul_cancel₀ hk,map_one]

  have scale (P Q U : CRT.Ring n) (h : U ∣ P - z * Q) : U ∣ z' * P - Q := by
    have := dvd_mul_of_dvd_right h z'
    rwa [mul_sub, ← mul_assoc, hz', one_mul] at this
  refine ⟨z' * (A - (X j - X i) * R),?_,?_⟩
  · apply scale
    rw [sub_right_comm]
    exact dvd_sub hA (dvd_mul_right _ _)
  · apply scale
    rw [hbase,sub_right_comm]
    refine dvd_sub ?_ (dvd_mul_right _ _)
    convert dvd_neg.mpr hB using 1
    unfold B z
    ring

end IsoComm.Chart.Word
