import Proof.V19CxTotal

/-!
# Chain contraction on an augmented simplex

We first work before quotienting by the graph ideals. The differential
and the contraction have opposite signs on every off-diagonal pair.
-/

noncomputable section
namespace IsoComm.V19.Cx.Symm

variable {m : ℕ} {R : Type} [CommRing R] {E : Finset (Fin m)} {i k : Fin m}

abbrev FamilyR (R : Type) (m : ℕ) := Finset (Fin m) → R

def bd (F : FamilyR R m) (E : Finset (Fin m)) : R :=
  ∑ k ∈ E, sign R E k * F (E.erase k)

def fill (i : Fin m) (F : FamilyR R m) (E : Finset (Fin m)) : R :=
  if i ∈ E then 0 else sign R (insert i E) i * F (insert i E)

theorem bd_add (F G : FamilyR R m) : bd (F+G) = bd F + bd G := by
  funext E
  simp only [bd,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem bd_sub (F G : FamilyR R m) : bd (F-G) = bd F - bd G := by
  funext E
  simp only [bd,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma sgn_in (R : Type) [CommRing R] (h : i ∉ E) (hlt : i < k) :
    sign R (insert i E) k = -sign R E k := by
  rw [sign,sign,Finset.filter_insert,ite_eq_left hlt,Finset.card_insert_of_notMem
    (by simp [h]), pow_succ, mul_neg_one]

lemma sgn_out (R : Type) [CommRing R] (hle : k ≤ i) :
    sign R (insert i E) k = sign R E k := by
  rw [sign,sign,Finset.filter_insert,ite_eq_right (not_lt.mpr hle)]

lemma cross (R : Type) [CommRing R] (hi : i ∉ E) (hk : k ∈ E) :
    sign R E k * sign R (insert i (E.erase k)) i =
      -(sign R (insert i E) i * sign R (insert i E) k) := by
  have hn : i ≠ k := ne_of_mem_of_not_mem hk hi |>.symm
  rw [sgn_out R (le_refl i),sgn_out R (le_refl i)]
  rcases lt_or_gt_of_ne hn with hl|hl
  · rw [sgn_in R hi hl]
    have h : sign R (E.erase k) i = sign R E i := by
      rw [sign,sign,Finset.filter_erase,Finset.erase_eq_of_notMem (by simp [hl.not_gt])]
    rw [h,mul_neg,neg_neg,mul_comm]
  · rw [sgn_out R hl.le]
    have h := sgn_in R (Finset.notMem_erase k E) hl
    rw [Finset.insert_erase hk] at h
    rw [h,neg_mul,neg_neg,mul_comm]

theorem bd_fill_belongs (F : FamilyR R m) (hi : i ∈ E) :
    bd (fill i F) E = F E := by
  rw [bd,Finset.sum_eq_single i]
  · rw [fill,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hi,← mul_assoc,
      sign_square,one_mul]
  · intro k _ hki
    simp [fill,Finset.mem_erase,hi,hki.symm]
  · exact fun h => (h hi).elim

theorem contraction (i : Fin m) (F : FamilyR R m) (E : Finset (Fin m)) :
    bd (fill i F) E + fill i (bd F) E = F E := by
  by_cases hi : i ∈ E
  · rw [bd_fill_belongs F hi, fill,ite_eq_left hi,add_zero]
  rw [fill,ite_eq_right hi,bd,bd,Finset.sum_insert hi,Finset.erase_insert hi,
    mul_add,← mul_assoc,sign_square,one_mul,add_left_comm,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (congrArg (F E + ·) (Finset.sum_eq_zero fun k hk => ?_)).trans (add_zero _)
  have hne : i ≠ k := (ne_of_mem_of_not_mem hk hi).symm
  rw [fill,ite_eq_right (by simp [hi]),Finset.erase_insert_of_ne hne,
    ← mul_assoc,← mul_assoc,cross R hi hk,neg_mul,neg_add_cancel]

end IsoComm.V19.Cx.Symm
