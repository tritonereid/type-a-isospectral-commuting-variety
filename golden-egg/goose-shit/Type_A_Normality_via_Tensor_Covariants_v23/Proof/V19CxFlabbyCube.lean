import Proof.V19CxOneFace

/-! Exactness of a cube with relative extension of sections. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open Cx

variable {R : Type} [CommRing R] {t d : ℕ} {C : Cube R t} {j : Fin t}

/-- Extension along each vertex, keeping all specified restrictions zero. -/
def Extends (C : Cube R t) : Prop :=
  ∀ (D : Finset (Fin t)) (j : Fin t) (A : Finset (Fin t)) (x : C.obj (insert j D)),
    (∀ i ∈ A, C.map (Finset.subset_insert i _) x = 0) →
    ∃ y : C.obj D, C.map (Finset.subset_insert j _) y = x ∧
      ∀ i ∈ A, C.map (Finset.subset_insert i _) y = 0

lemma eliminate_more (h : Extends C) (x : C.Term (d+1)) (hd : C.d (d+1) x = 0)
    (A : Finset (Fin t)) (hA : ∀ i ∈ A, away (C:=C) x i) (j : Fin t) :
    ∃ y : C.Term d, ∀ i ∈ insert j A, away (C:=C) (x - C.d d y) i := by
  have hy (D : Cell t d) : ∃ y : C.obj D.val, (j ∈ D.val → y = 0) ∧
      (∀ hn : j ∉ D.val, C.map (Finset.subset_insert j _) y =
        sign R (insert j D.val) j • x (up D hn)) ∧
      ∀ i ∈ A, C.map (Finset.subset_insert i _) y = 0 := by
    by_cases hj : j ∈ D.val
    · exact ⟨0,fun _ => rfl,fun h => (h hj).elim,fun _ _ => map_zero _⟩
    obtain ⟨y,hy,hy'⟩ := h D.val j A (sign R (insert j D.val) j • x (up D hj))
      (fun i hi => by rw [map_smul,away_zero (hA i hi) hd (up D hj),smul_zero])
    exact ⟨y,fun h => (hj h).elim,fun _ => hy,hy'⟩
  choose y hy₁ hy₂ hy₃ using hy
  refine ⟨y,fun i hi => ?_⟩
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact eliminate hy₁ hy₂
  intro D hD
  rw [Pi.sub_apply,hA i hi D hD,zero_d (x:=y) (fun E => hy₃ E i hi) D hD,sub_zero]

def Exact (C : Cube R t) : Prop :=
  ∀ (d : ℕ) (x : C.Term (d+1)), C.d (d+1) x = 0 → ∃ y, C.d d y = x

/-- Relative extension suffices for exactness in every positive degree. -/
theorem Extends.exact (h : Extends C) : Exact C := by
  intro d x hd
  have aux (A : Finset (Fin t)) :
      ∃ y : C.Term d, ∀ i ∈ A, away (C:=C) (x - C.d d y) i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert j A _ ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := eliminate_more h _ (by rw [map_sub,hd,C.d_d,sub_self]) A hy j
      exact ⟨y + z,by rw [map_add,← sub_sub]; exact hz⟩
  obtain ⟨y,hy⟩ := aux Finset.univ
  refine ⟨y,Eq.symm (sub_eq_zero.mp ?_)⟩
  funext D
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < D.val.card by rw [D.property]; exact Nat.succ_pos d)
  exact hy j (Finset.mem_univ _) D hj

end IsoComm.V19.Cech.Direct

