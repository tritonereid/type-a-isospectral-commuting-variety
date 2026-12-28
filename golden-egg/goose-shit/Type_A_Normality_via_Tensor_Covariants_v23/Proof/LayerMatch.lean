import Proof.LayerOrder
import Proof.PivotDefect

/-!
# Realization of an admissible degree by a monic product

The colour matching supplies minors for all positions beyond the deficit.
Spend the xⱼ and yⱼ exponents on the first positions, where a coordinate
difference replaces the minor. Every remaining exponent belongs to the
polynomial coefficient ring.
-/

noncomputable section
namespace IsoComm.Chart

variable {n r d : ℕ} {i j : Fin n}

namespace Match

def spend (e x : ℕ) (p : Fin d) : Option Bool :=
  if p.val < e then some (decide (p.val < x)) else none

def stage (i j : Fin n) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) :
    VarsR n r →₀ ℕ :=
  (∑ k ∈ exterior i j, Finsupp.single (gVar (w k) k) 1) +
    Finsupp.single (gVar u i) 1 + Finsupp.single (gVar v j) 1 + extra j t

lemma stage_x (w : Fin n → Fin r) (u v : Fin r) (e x : ℕ) (p : Fin d) (k : Fin n) :
    stage i j w u v (spend e x p) (xVar k) =
      if k = j ∧ p.val < e ∧ p.val < x then 1 else 0 := by
  by_cases h : p.val < e <;> by_cases f : p.val < x <;>
    simp [stage,spend,h,f,extra,xVar,yVar,gVar,sum_apply,Finsupp.single_apply]

lemma stage_y (w : Fin n → Fin r) (u v : Fin r) (e x : ℕ) (p : Fin d) (k : Fin n) :
    stage i j w u v (spend e x p) (yVar k) =
      if k = j ∧ p.val < e ∧ x ≤ p.val then 1 else 0 := by
  by_cases h : p.val < e <;> by_cases f : p.val < x <;>
    simp [stage,spend,h,f,extra,xVar,yVar,gVar,sum_apply,Finsupp.single_apply,← not_lt]

lemma stage_g (h : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool)
    (a : Fin r) (k : Fin n) :
    stage i j w u v t (gVar a k) =
      if (if k = i then u else if k = j then v else w k) = a then 1 else 0 := by
  have he : extra (r := r) j t (gVar a k) = 0 := by
    rcases t with _|(_|_) <;> simp [extra,xVar,yVar,gVar]
  rw [stage, add_apply, he, add_zero, add_apply, add_apply, sum_apply]
  have hz (l : Fin n) (h : l ≠ k) :
      (Finsupp.single (gVar (w l) l) (1 : ℕ)) (gVar a k) = 0 := by
    simp [gVar,Ne.symm h]
  by_cases hi : k = i
  · rw [Finset.sum_eq_zero (fun l hl => hz l (hi.symm ▸ (Finset.mem_filter.mp hl).2.1))]
    subst k
    simp [gVar,Finsupp.single_apply,h,eq_comm]
  by_cases hj : k = j
  · rw [Finset.sum_eq_zero (fun l hl => hz l (hj.symm ▸ (Finset.mem_filter.mp hl).2.2))]
    subst k
    simp [gVar,Finsupp.single_apply,h,eq_comm]
  have hk : k ∈ exterior i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩
  rw [Finset.sum_eq_single_of_mem k hk
    (fun l _ hl => hz l hl)]
  simp [gVar,Finsupp.single_apply,hi,hj]
  simp only [eq_comm]

def stages (i j : Fin n) (w : Fin n → Fin d → Fin r) (u v : Fin d → Fin r)
    (e x : ℕ) : VarsR n r →₀ ℕ :=
  ∑ p, stage i j (fun k => w k p) (u p) (v p) (spend e x p)

variable (w : Fin n → Fin d → Fin r) (u v : Fin d → Fin r) (e x : ℕ)

lemma stages_x (k : Fin n) :
    stages i j w u v e x (xVar k) ≤ if k = j then x else 0 := by
  rw [stages, sum_apply]
  simp only [stage_x, Finset.sum_boole, Nat.cast_id]
  by_cases hk : k = j
  · conv_rhs => rw [ite_eq_left hk, ← Finset.card_range x]
    refine Finset.card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2.2
  · simp [hk]

lemma stages_y (k : Fin n) :
    stages i j w u v e x (yVar k) ≤ if k = j then e - x else 0 := by
  rw [stages, sum_apply]
  simp only [stage_y, Finset.sum_boole, Nat.cast_id]
  by_cases hk : k = j
  · conv_rhs => rw [ite_eq_left hk, ← Finset.card_range (e-x)]
    refine Finset.card_le_card_of_injOn (fun p => p.val - x) ?_ ?_
    · intro p hp
      obtain ⟨hp,hp'⟩ := (Finset.mem_filter.mp hp).2.2
      apply Finset.mem_range.mpr
      dsimp
      omega
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2.2.2
      have hq' := (Finset.mem_filter.mp hq).2.2.2
      dsimp at he
      omega
  · simp [hk]

lemma stages_g (h : i ≠ j) (m : VarsR n r →₀ ℕ)
    (hw : ∀ k a, (Finset.univ.filter (fun p => w k p = a)).card = m (gVar a k))
    (hu : ∀ a, (Finset.univ.filter (fun p => u p = a)).card = m (gVar a i))
    (hv : ∀ a, (Finset.univ.filter (fun p => v p = a)).card = m (gVar a j))
    (a : Fin r) (k : Fin n) :
    stages i j w u v e x (gVar a k) = m (gVar a k) := by
  rw [stages, sum_apply]
  simp only [stage_g h]
  by_cases hi : k = i
  · subst k
    simpa using hu a
  by_cases hj : k = j
  · subst k
    simpa [h.symm] using hv a
  simpa [hi,hj] using hw k a

lemma stages_lead (h : i ≠ j) (hgood : ∀ p, e ≤ p.val → u p < v p) :
    HasLead i j d (stages i j w u v e x) := by
  have hl (p : Fin d) : HasLead i j 1 (stage i j (fun k => w k p) (u p) (v p) (spend e x p)) :=
    HasLead.layer h _ _ _ _ (fun ht => hgood p (by simpa [spend] using ht))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one, stages]
    using HasLead.prod (s := Finset.univ) (k := fun _ => 1) (fun p _ => hl p)

end Match

theorem hasLead_of_defect (hij : i ≠ j) (m : VarsR n r →₀ ℕ)
    (hw : ∀ k, ∑ a, m (gVar a k) = d)
    (hd : defect (fun a => m (gVar a i)) (fun a => m (gVar a j)) ≤
      m (xVar j) + m (yVar j)) : HasLead i j d m := by
  let α (k : Fin n) (a : Fin r) := m (gVar a k)
  let w (k : Fin n) (p : Fin d) := ((Match.enumeration (α := α k) (hw k)).symm p).1
  have hw' (k : Fin n) (a : Fin r) :
      (Finset.univ.filter (fun p => w k p = a)).card = m (gVar a k) :=
    Match.count_eq (Match.enumeration (α := α k) (hw k)).symm a
  obtain ⟨u,v,hu,hv,hgood⟩ := match_colours (α i) (α j) (hw i) (hw j)
  let e := defect (α i) (α j)
  let x := m (xVar j)
  let q := Match.stages i j w u v e x
  have hg (a : Fin r) (k : Fin n) : q (gVar a k) = m (gVar a k) :=
    Match.stages_g w u v e x hij m hw' hu hv a k
  have hqm : q ≤ m := by
    rintro (⟨a,k⟩|k|k)
    · exact (hg a k).le
    · apply (Match.stages_x (i := i) (j := j) w u v e x k).trans
      split
      · subst k; exact le_rfl
      · exact Nat.zero_le _
    · apply (Match.stages_y (i := i) (j := j) w u v e x k).trans
      split
      · subst k
        apply Nat.sub_le_iff_le_add.mpr
        rw [add_comm]
        exact hd
      · exact Nat.zero_le _
  have hb : HasLead i j 0 (m-q) := HasLead.base i j _ fun a k => by
    rw [Finsupp.tsub_apply, hg, tsub_self]
  rw [← add_tsub_cancel_of_le hqm]
  exact (Match.stages_lead w u v e x hij hgood).mul hb

end IsoComm.Chart
