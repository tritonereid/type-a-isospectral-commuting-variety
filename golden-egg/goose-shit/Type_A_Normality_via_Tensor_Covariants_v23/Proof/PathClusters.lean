import Proof.PathBlock

/-!
# Triangles and disjoint edge pairs

The rank-two and rank-three triangular constructions supply all local
data required for the interpolation theorem with powers. Disjoint
pairs use independent factors on their two windows.
-/

noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open CRT

variable {n m d : ℕ}

private lemma cluster_sharp {e a : Edge n} (z : Idx n m) (hz : Balanced d z)
    (hs : e.1 = a.1 ∨ e.1 = a.2 ∨ e.2 = a.1 ∨ e.2 = a.2)
    {k : ℕ} (hk : (({e.1,e.2} ∪ {a.1,a.2}) : Finset _).card = k)
    (hr : ∀ r (b : Idx k r), Balanced d b → Realize d b) :
    LocalSharp (fun i j => Cluster e a (i,j)) d z := by
  let S : Finset (Fin n) := {e.1,e.2} ∪ {a.1,a.2}
  let p := S.orderEmbOfFin hk
  apply (block_sharp p hz hr).congr
  intro i j _
  have hp : Set.range p = ↑S := S.range_orderEmbOfFin hk
  simp only [InBlock,hp,S,Finset.mem_coe,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Cluster,Prod.ext_iff,or_assoc]
  constructor
  · exact fun h => .inr (.inr ⟨hs,h⟩)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,h⟩)
  · simp
  · simp
  exact h

private lemma separate_sharp {e a : Edge n} (he : e.1 < e.2) (ha : a.1 < a.2)
    (z : Idx n m) (hz : Balanced d z)
    (hs : ¬(e.1 = a.1 ∨ e.1 = a.2 ∨ e.2 = a.1 ∨ e.2 = a.2))
    (hr : ∀ r (b : Idx 2 r), Balanced d b → Realize d b) :
    LocalSharp (fun i j => Cluster e a (i,j)) d z := by
  let S : Finset (Fin n) := {e.1,e.2}
  let T : Finset (Fin n) := {a.1,a.2}
  let p := S.orderEmbOfFin (Finset.card_pair he.ne)
  let q := T.orderEmbOfFin (Finset.card_pair ha.ne)
  have hp : Set.range p = ↑S := S.range_orderEmbOfFin _
  have hq : Set.range q = ↑T := T.range_orderEmbOfFin _
  have hd (i j) : p i ≠ q j := by
    have hi : p i ∈ Set.range p := ⟨i,rfl⟩
    have hj : q j ∈ Set.range q := ⟨j,rfl⟩
    simp only [hp,hq,S,T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
    grind
  apply (double_sharp p q hd hz hr hr).congr
  intro i j hij
  simp only [InBlock,hp,hq,S,T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,
    Cluster,hs,false_and,or_false,Prod.ext_iff]
  grind

theorem clusters_of_three
    (h2 : ∀ m d (a : Idx 2 m), Balanced d a → Realize d a)
    (h3 : ∀ m d (a : Idx 3 m), Balanced d a → Realize d a)
    {n m d : ℕ} (e a : CRT.Edge n) (he : e.1 < e.2) (ha : a.1 < a.2)
    (z : Idx n m) (hz : Balanced d z) :
    LocalSharp (fun i j => CRT.Cluster e a (i,j)) d z := by
  by_cases hs : e.1 = a.1 ∨ e.1 = a.2 ∨ e.2 = a.1 ∨ e.2 = a.2
  · let S : Finset (Fin n) := {e.1,e.2}
    let T : Finset (Fin n) := {a.1,a.2}
    have hS : S.card = 2 := Finset.card_pair he.ne
    have hT : T.card = 2 := Finset.card_pair ha.ne
    have hn : 0 < (S ∩ T).card := by
      apply Finset.card_pos.mpr
      rcases hs with h|h|h|h
      · exact ⟨e.1,by simp [S,T,h]⟩
      · exact ⟨e.1,by simp [S,T,h]⟩
      · exact ⟨e.2,by simp [S,T,h]⟩
      · exact ⟨e.2,by simp [S,T,h]⟩
    have hu := Finset.card_union_add_card_inter S T
    have hl := Finset.card_le_card (show S ⊆ S ∪ T from Finset.subset_union_left)
    rcases (show (S ∪ T).card = 2 ∨ (S ∪ T).card = 3 by omega) with h|h
    · exact cluster_sharp z hz hs h (fun _ => h2 _ d)
    exact cluster_sharp z hz hs h (fun _ => h3 _ d)
  exact separate_sharp he ha z hz hs (fun _ => h2 _ d)

end IsoComm.Chart.Stair.ModulePath
