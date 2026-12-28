import Proof.V19CxSquare

/-! Eliminating the faces through a vertex in a signed cube. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open Cx

variable {R : Type} [CommRing R] {t d : ℕ} {C : Cube R t} {j : Fin t}

def away (x : C.Term d) (j : Fin t) : Prop :=
  ∀ D : Cell t d, j ∈ D.val → x D = 0

abbrev up (D : Cell t d) (h : j ∉ D.val) : Cell t (d+1) :=
  ⟨insert j D.val, by rw [Finset.card_insert_of_notMem h,D.property]⟩

lemma up_exists (E : Cell t (d+1)) (h : j ∈ E.val) :
    ∃ D : Cell t d, ∃ hn : j ∉ D.val, up D hn = E := by
  exact ⟨without E ⟨j,h⟩,Finset.notMem_erase _ _,Subtype.ext (Finset.insert_erase h)⟩

lemma one_face {x : C.Term d} (hx : away (C:=C) x j) (D : Cell t d) (hn : j ∉ D.val) :
    C.d d x (up D hn) = sign R (insert j D.val) j • C.map (Finset.subset_insert j D.val) (x D) := by
  let E := up D hn
  let k : ↥E.val := ⟨j,Finset.mem_insert_self j _⟩
  rw [C.d_apply,Finset.sum_eq_single k]
  · exact congrArg (sign R (insert j D.val) j • ·)
      (C.map_congr x _ _ (Subtype.ext (Finset.erase_insert hn)))
  · intro i _ hi
    have hn' : j ≠ i.val := fun h => hi (Subtype.ext h.symm)
    rw [hx (without E i) (Finset.mem_erase.mpr ⟨hn',k.property⟩),map_zero,smul_zero]
  · exact fun h => (h (Finset.mem_univ k)).elim

lemma away_zero {x : C.Term d} (hx : away (C:=C) x j) (hd : C.d d x = 0) (D : Cell t d) :
    C.map (Finset.subset_insert j D.val) (x D) = 0 := by
  by_cases h : j ∈ D.val
  · rw [hx D h,map_zero]
  have e := congrFun hd (up D h)
  rw [one_face hx,Pi.zero_apply] at e
  have e' := congrArg (sign R (insert j D.val) j • ·) e
  simpa only [smul_smul,sign_square,one_smul,smul_zero] using e'

lemma zero_away {x : C.Term d}
    (hx : ∀ D, C.map (Finset.subset_insert j D.val) (x D) = 0) :
    away (C:=C) x j := by
  intro D h
  suffices aux : ∀ E (h : D.val ⊆ E), E = D.val → C.map h (x D) = 0 → x D = 0 from
    aux _ _ (Finset.insert_eq_of_mem h) (hx D)
  rintro _ _ rfl
  rw [C.refl]
  exact id

lemma zero_d {x : C.Term d}
    (hx : ∀ D, C.map (Finset.subset_insert j D.val) (x D) = 0) :
    away (C:=C) (C.d d x) j := by
  intro D h
  rw [C.d_apply]
  apply Finset.sum_eq_zero
  intro i _
  have e := congrArg (C.map (D:=insert j (without D i).val) (E:=D.val)
    (Finset.insert_subset h (without_subset D i))) (hx (without D i))
  rw [C.trans,map_zero] at e
  rw [e,smul_zero]

lemma eliminate {x : C.Term (d+1)} {y : C.Term d} (hy : away (C:=C) y j)
    (he : ∀ (D : Cell t d) (hn : j ∉ D.val),
      C.map (Finset.subset_insert j D.val) (y D) = sign R (insert j D.val) j • x (up D hn)) :
    away (C:=C) (x - C.d d y) j := by
  intro E hE
  obtain ⟨D,hn,rfl⟩ := up_exists E hE
  rw [Pi.sub_apply,one_face hy,he D hn,smul_smul,sign_square,one_smul,sub_self]

end IsoComm.V19.Cech.Direct

