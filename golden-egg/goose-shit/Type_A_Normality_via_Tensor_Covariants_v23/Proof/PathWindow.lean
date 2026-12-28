import Proof.PathPair
import Proof.StairSpace
import Mathlib.Data.Finset.Sort

/-!
# Restricting a balanced path to a set of columns

The retained steps have their induced chronological order. Thus the
level at each retained step and all crossing counts within the chosen
columns are unchanged.
-/

noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

variable {n r N M d : ℕ}

structure Window (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M)
    (a : Idx N M) (b : Idx n r) : Prop where
  levels : ∀ i, a.1 (p i) = b.1 i
  steps : ∀ s, a.2 (t s) = p (b.2 s)
  outside : ∀ u, u ∉ Set.range t → a.2 u ∉ Set.range p

variable {p : Fin n ↪o Fin N} {t : Fin r ↪o Fin M}
  {a : Idx N M} {b : Idx n r}

lemma exists_window (p : Fin n ↪o Fin N) (a : Idx N M) :
    ∃ r, ∃ t : Fin r ↪o Fin M, ∃ b : Idx n r, Window p t a b := by
  classical
  let S := Finset.univ.filter (fun u => a.2 u ∈ Set.range p)
  let t := S.orderEmbOfFin rfl
  have ht (s) : a.2 (t s) ∈ Set.range p :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl s)).2
  choose g hg using ht
  refine ⟨S.card,t,(a.1 ∘ p,g),fun _ => rfl,fun s => (hg s).symm,?_⟩
  intro u hu he
  apply hu
  rw [show Set.range t = ↑S from S.range_orderEmbOfFin _]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

namespace Window

lemma card_filter (h : Window p t a b) (i : Fin n)
    {V : Fin r → Prop} {W : Fin M → Prop} [DecidablePred V] [DecidablePred W]
    (he : ∀ s, W (t s) ↔ V s) :
    (Finset.univ.filter fun s => b.2 s = i ∧ V s).card =
    (Finset.univ.filter fun u => a.2 u = p i ∧ W u).card := by
  refine Finset.card_bij (fun s _ => t s) ?_ (fun _ _ _ _ h => t.injective h) ?_
  · intro s hs
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,h.steps,p.injective.eq_iff,he] using hs
  intro u hu
  obtain ⟨_,hui,huw⟩ := Finset.mem_filter.mp hu
  have ht : u ∈ Set.range t := by
    by_contra hn
    exact h.outside u hn ⟨i,hui.symm⟩
  obtain ⟨s,rfl⟩ := ht
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,(he s).mp huw⟩,rfl⟩
  exact p.injective ((h.steps s).symm.trans hui)

lemma degree_eq (h : Window p t a b) (i : Fin n) : degree b.2 i = degree a.2 (p i) := by
  simpa only [degree,and_true] using h.card_filter i
    (V:=fun _ => True) (W:=fun _ => True) (fun _ => Iff.rfl)

lemma balanced (h : Window p t a b) (ha : Balanced d a) : Balanced d b :=
  fun i => (h.degree_eq i).trans (ha _)

lemma ht_eq (h : Window p t a b) (i : Fin n) (s : Fin r) :
    Ht a.1 a.2 (t s).val (p i) = Ht b.1 b.2 s.val i := by
  rw [Ht,Ht,h.levels]
  congr 1
  have hc := h.card_filter i (V:=fun u => u.val < s.val)
    (W:=fun u => u.val < (t s).val) (fun _ => t.lt_iff_lt)
  simpa only [and_comm] using hc.symm

lemma cost_eq (h : Window p t a b) (i j : Fin n) :
    cost b.1 b.2 i j = cost a.1 a.2 (p i) (p j) := by
  exact h.card_filter i (V:=fun s => Ht b.1 b.2 s.val i = Ht b.1 b.2 s.val j)
    (W:=fun u => Ht a.1 a.2 u.val (p i) = Ht a.1 a.2 u.val (p j))
    (fun s => by rw [h.ht_eq,h.ht_eq])

end Window
end IsoComm.Chart.Stair.ModulePath
