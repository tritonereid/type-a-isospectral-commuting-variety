import Proof.WordRow
import Proof.CRT
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Triangular lifting on the degree-one coefficient module

Each equation has its least word as pivot. Once compatibility on pairs and
triangles has been checked, we can complete a partially prescribed function
by correcting the pivots in decreasing order. The diagonal factor for each
basis vector is the product of its pivot differences.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word

variable {n r D : ℕ}
abbrev Family (n r D : ℕ) := Word n r D → CRT.Ring n

def Correct (F : Family n r D) (m : Word n r D) :=
  ∀ i j, m.Pivot i j → X j - X i ∣ Res F m i j

def CompatibleRows (n r D : ℕ) : Prop :=
  ∀ (m : Word n r D) (F : Family n r D), (∀ q, m < q → Correct F q) →
    CRT.Compatible m.Pivot (Res F m)

def space (n r D : ℕ) : Submodule (CRT.Ring n) (Family n r D) where
  carrier := {F | ∀ m, Correct F m}
  zero_mem' := by intro m i j _; simp [Res]
  add_mem' := by
    intro F G h k m i j hp
    simp only [Res, Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add (h m i j hp) (k m i j hp)
  smul_mem' := by
    intro c F h m i j hp
    simp only [Res,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact dvd_mul_of_dvd_right (h m i j hp) _

lemma mem_space_iff (F : Family n r D) :
    F ∈ space n r D ↔ ∀ m i j, i ≠ j → X j - X i ∣ Res F m i j := by
  constructor
  · intro h m i j hij
    obtain ⟨q,hq,hp⟩ := exists_pivot m hij
    rw [← res_eq F hq]
    exact h q i j hp
  · exact fun h m i j hp => h m i j (m.pivot_ne hp)

variable {m q : Word n r D} {F G : Family n r D}

lemma Correct.agree (hf : Correct F m) (h : ∀ q, m ≤ q → G q = F q) : Correct G m := by
  intro i j hp
  have he : Res G m i j = Res F m i j :=
    Finset.sum_congr rfl fun q hq => h q (Row.le hq hp)
  rw [he]
  exact hf i j hp

lemma patch (hc : CompatibleRows n r D) (m : Word n r D) (F : Family n r D)
    (h : ∀ q, m < q → Correct F q) :
    ∃ G : Family n r D, (∀ q, m ≤ q → Correct G q) ∧ (∀ q, m < q → G q = F q) := by
  obtain ⟨P,hP⟩ := CRT.interpolate m.Pivot (Res F m)
    (fun i j => (m.pivot_comm i j).mp) (fun _ _ hp => m.pivot_ne hp)
    (res_comm F m) (hc m F h)
  let H : Family n r D := Pi.single m P
  have hEq (q : Word n r D) (hq : m < q) : (F-H) q = F q := by
    simp [H,hq.ne']
  refine ⟨F-H, ?_, hEq⟩
  intro q hq
  rcases eq_or_lt_of_le hq with rfl|hl
  · intro i j hp
    have hd := dvd_neg.mpr (hP i j hp : X j - X i ∣ P - Res F _ i j)
    simpa only [H, Res, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq', self_mem_row, ite_true, neg_sub] using hd
  · exact (h _ hl).agree (fun a ha => hEq a (hl.trans_le ha))

theorem complete (hc : CompatibleRows n r D) (m : Word n r D) (F : Family n r D)
    (h : ∀ q, m ≤ q → Correct F q) :
    ∃ G : space n r D, ∀ q, m ≤ q → G.val q = F q := by
  classical
  let _ : WellFoundedLT (Word n r D) := Finite.to_wellFoundedLT
  induction m using WellFoundedLT.induction generalizing F with
  | ind m ih =>
    by_cases hall : ∀ p, Correct F p
    · exact ⟨⟨F,hall⟩,fun _ _ => rfl⟩
    let S := Finset.univ.filter (fun p => ¬ Correct F p)
    have hs : S.Nonempty := by
      obtain ⟨p,hp⟩ := not_forall.mp hall
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
    let k := S.max' hs
    have hk : k < m := lt_of_not_ge fun hkm =>
      (Finset.mem_filter.mp (show k ∈ S from Finset.max'_mem _ _)).2 (h k hkm)
    have hprev (q : Word n r D) (hq : k < q) : Correct F q := by
      by_contra hq'
      exact hq.not_ge (Finset.le_max' S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq'⟩))
    obtain ⟨G,hG,he⟩ := patch hc k F hprev
    obtain ⟨U,hU⟩ := ih k hk G hG
    exact ⟨U, fun q hq => (hU q (hk.le.trans hq)).trans (he q (hk.trans_le hq))⟩

open scoped Classical in
def edges (m : Word n r D) : Finset (CRT.Edge n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ m.Pivot e.1 e.2

@[simp] theorem mem_edges {e : CRT.Edge n} :
    e ∈ m.edges ↔ e.1 < e.2 ∧ m.Pivot e.1 e.2 := by simp [edges]

def factor (m : Word n r D) : CRT.Ring n :=
  ∏ a ∈ m.edges, CRT.diff a

theorem factor_ne (m : Word n r D) : m.factor ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact sub_ne_zero.mpr (X_injective.ne (mem_edges.mp ha).1.ne')

lemma diff_dvd_factor (m : Word n r D) {i j : Fin n} (hp : m.Pivot i j) :
    X j - X i ∣ m.factor := by
  have hd (a : CRT.Edge n) (ha : a ∈ m.edges) : CRT.diff a ∣ m.factor :=
    Finset.dvd_prod_of_mem CRT.diff ha
  rcases (m.pivot_ne hp).lt_or_gt with h|h
  · exact hd (i,j) (mem_edges.mpr ⟨h,hp⟩)
  rw [← neg_sub (X i : CRT.Ring n) (X j),neg_dvd]
  exact hd (j,i) (mem_edges.mpr ⟨h,(m.pivot_comm i j).mp hp⟩)
lemma factor_dvd (G : space n r D) (m : Word n r D) (h : ∀ q, m < q → G.val q = 0) :
    m.factor ∣ G.val m := by
  have hs : CRT.Simple m.edges := by
    intro a ha hb
    exact (mem_edges.mp ha).1.asymm (mem_edges.mp hb).1
  have hd (a : CRT.Edge n) (ha : a ∈ m.edges) : CRT.diff a ∣ G.val m := by
    have hp := (mem_edges.mp ha).2
    have he : Res G.val m a.1 a.2 = G.val m := by
      exact Finset.sum_eq_single_of_mem m (m.self_mem_row _ _)
        (fun q hq hne => h q (lt_of_le_of_ne (Row.le hq hp) hne.symm))
    rw [← he]
    exact G.property _ _ _ hp
  simpa only [pow_one,factor,CRT.diff] using yDiff_prod_dvd m.edges (fun _ _ => 1) hs
    (P := G.val m) (fun a ha => by simpa only [pow_one,CRT.diff] using hd a ha)

theorem triangular (hc : CompatibleRows n r D) (m : Word n r D) :
    ∃ F : space n r D, F.val m = m.factor ∧ ∀ q, m < q → F.val q = 0 := by
  let U : Family n r D := Pi.single m m.factor
  have he (q : Word n r D) (hq : m < q) : U q = 0 := by simp [U,hq.ne']
  have h (q : Word n r D) (hq : m ≤ q) : Correct U q := by
    intro i j hp
    rcases eq_or_lt_of_le hq with rfl|hl
    · simpa only [Res,U,Pi.single_apply,Finset.sum_ite_eq',self_mem_row,ite_true] using m.diff_dvd_factor hp
    have hr : Res U q i j = 0 := Finset.sum_eq_zero fun a ha =>
      he a (hl.trans_le (Row.le ha hp))
    rw [hr]; exact dvd_zero _
  obtain ⟨F,hF⟩ := complete hc m U h
  exact ⟨F,(hF m le_rfl).trans (by simp [U]), fun q hq => (hF q hq.le).trans (he q hq)⟩


variable (T : Word n r D → space n r D)
  (hT : ∀ m, (T m).val m = m.factor ∧ ∀ q, m < q → (T m).val q = 0)

private lemma last_index {F : Family n r D} (h : F ≠ 0) :
    ∃ m, F m ≠ 0 ∧ ∀ q, m < q → F q = 0 := by
  classical
  let s := Finset.univ.filter fun q => F q ≠ 0
  obtain ⟨p,hp⟩ := Function.ne_iff.mp h
  have hs : s.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  intro q hq
  by_contra he
  exact hq.not_ge (Finset.le_max' s q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

include hT in
theorem independent : LinearIndependent (CRT.Ring n) T := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  by_cases h : g = 0
  · simp [h]
  obtain ⟨m,hm,hq⟩ := last_index h
  have he := congrArg (fun F : space n r D => F.val m) hg
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
    smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) (fun q _ hne => ?_)] at he
  · rw [(hT m).1] at he
    exact (mul_ne_zero hm m.factor_ne he).elim
  · rcases hne.lt_or_gt with hl|hl
    · rw [(hT q).2 m hl,mul_zero]
    · rw [hq q hl,zero_mul]


include hT in
theorem spanning : ⊤ ≤ Submodule.span (CRT.Ring n) (Set.range T) := by
  let S := Submodule.span (CRT.Ring n) (Set.range T)
  have hs (m : Word n r D) (F : space n r D) (hf : ∀ q, m < q → F.val q = 0) :
      F ∈ S := by
    let _ : WellFoundedLT (Word n r D) := Finite.to_wellFoundedLT
    induction m using WellFoundedLT.induction generalizing F with
    | ind m ih =>
      obtain ⟨c,hc⟩ := factor_dvd F m hf
      let G := F - c • T m
      have hg (q : Word n r D) (hq : m ≤ q) : G.val q = 0 := by
        change F.val q - c * (T m).val q = 0
        rcases eq_or_lt_of_le hq with rfl|hl
        · rw [(hT _).1, hc, mul_comm, sub_self]
        · rw [hf q hl,(hT m).2 q hl,mul_zero,sub_self]
      have hG : G ∈ S := by
        by_cases h : G.val = 0
        · rw [show G = 0 from Subtype.ext h]; exact S.zero_mem
        obtain ⟨p,hp,hp'⟩ := last_index h
        exact ih p (lt_of_not_ge fun h => hp (hg p h)) G hp'
      simpa only [G,sub_add_cancel] using
        S.add_mem hG (S.smul_mem c (Submodule.subset_span (Set.mem_range_self m)))
  intro F _
  by_cases h : F.val = 0
  · rw [show F = 0 from Subtype.ext h]; exact S.zero_mem
  obtain ⟨m,_,hm⟩ := last_index h
  exact hs m F hm

theorem basis_of_compatible (hc : CompatibleRows n r D) :
    ∃ b : Module.Basis (Word n r D) (CRT.Ring n) (space n r D),
      ∀ m, (b m).val m = m.factor ∧ ∀ q, m < q → (b m).val q = 0 := by
  choose T hT using triangular hc
  refine ⟨Module.Basis.mk (independent T hT) (spanning T hT),?_⟩
  simpa only [Module.Basis.mk_apply] using hT

theorem free_of_compatible (hc : CompatibleRows n r D) :
    Module.Free (CRT.Ring n) (space n r D) :=
  Module.Free.of_basis (basis_of_compatible hc).choose

end IsoComm.Chart.Word
