import Proof.RowFiltered

/-!
# The active auxiliary columns

At the top projected degree, identifying two surviving columns leaves too
few active columns for an alternating form. This remains valid under any
individual translations of the spectral variables.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Independent

variable {n r q d : ℕ} {S : Finset (Fin n)} {P : PolyR n r} {u : Fin q → Fin r}
  {z : Vector n}

/-- Delete the entries of the auxiliary rows outside the selected set. -/
def trim (u : Fin q → Fin r) (S : Finset (Fin n)) : Rows n r r :=
  fun k j => if k ∈ Finset.univ.image u ∧ j ∉ S then 0 else v k j

lemma trim_shift (z : Vector n) (u : Fin q → Fin r) (S : Finset (Fin n)) (P : PolyR n r) :
    subst (trim u S) (Independent.shift z P) = Independent.shift z (subst (trim u S) P) := by
  have he : (subst (trim u S)).comp (Independent.shift z) = (Independent.shift z).comp (subst (trim u S)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|t)
    · change subst (trim u S) (Independent.shift z (v k j)) = Independent.shift z (subst (trim u S) (v k j))
      rw [shift_v,subst_v,trim];split <;> simp
    · simp only [AlgHom.comp_apply,shift_eigen,map_add,subst_eig]
      rw [show subst (trim u S) (C (z t)) = C (z t) from (subst (trim u S)).commutes _]
  exact DFunLike.congr_fun he P

lemma trim_rename (u : Fin q → Fin r) (P : PolyR n r)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    subst (trim u (S.erase j)) (rename (Word.collapse i j) P) =
      rename (Word.collapse i j) (subst (trim u S) P) := by
  have he : (subst (trim u (S.erase j))).comp (rename (Word.collapse i j)) =
      (rename (Word.collapse i j)).comp (subst (trim u S)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,l⟩|t|t)
    · rw [AlgHom.comp_apply,AlgHom.comp_apply,rename_X]
      change subst (trim u (S.erase j)) (v k (CRT.merge (i,j) l)) =
        rename (Word.collapse i j) (subst (trim u S) (v k l))
      rw [subst_v,subst_v,trim,trim]
      by_cases h : l = j
      · subst l; simp [CRT.merge,hj,hi,hij,v,Word.collapse,gVar]
      simp only [CRT.merge,h,ite_eq_right,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]
      split <;> simp [v,Word.collapse,gVar,CRT.merge,h]
    · simp [Word.collapse,xVar]
    · simp [Word.collapse,yVar]
  exact DFunLike.congr_fun he P

lemma Multi.collapse_rename (hp : Multi u P) (hS : S.card = q)
    (he : subst (trim u S) P = P) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    MvPolynomial.rename (Word.collapse i j) P = 0 := by
  have h : (S.erase j).card < q := (Finset.card_erase_lt_of_mem hj).trans_eq hS
  have hv := (hp.rename i j).collapse (trim u (S.erase j)) (S.erase j) h
    (by intro k l hl; rw [trim,ite_eq_left ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),hl⟩])
  rwa [trim_rename _ _ hi hj hij, he] at hv

namespace Contraction

variable {H : Contraction n}

lemma Selects.trim_T (h : H.Selects S) (f : Frame r q) (P : PolyR n r) :
    subst (trim f.u S) (subst (H.T 1 f) P) = subst (H.T 1 f) P := by
  have ha : f.a ∉ Finset.univ.image f.u := by
    intro hm;obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm; exact f.left i hi
  have hb : f.b ∉ Finset.univ.image f.u := by
    intro hm;obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm; exact f.right i hi
  have he : (subst (trim f.u S)).comp (subst (H.T 1 f)) = subst (H.T 1 f) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|t)
    · rw [AlgHom.comp_apply]
      change subst (trim f.u S) (subst (H.T 1 f) (v k j)) = subst (H.T 1 f) (v k j)
      rw [subst_v]
      by_cases hk : k ∈ Finset.univ.image f.u
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        rw [T_aux,map_mul,subst_coeff,subst_v,trim]
        split
        · rename_i hc; rw [h.kill _ hc.2,map_zero,zero_mul,zero_mul]
        · rfl
      by_cases hka : k = f.a
      · subst k; simp [T,rows,rel,trim,ha,hb,subst_coeff]
      by_cases hkb : k = f.b
      · subst k; simp [T,rows,rel,trim,ha,hb,hka,subst_coeff]
      simp [T,rows,trim,hk,hka,hkb,subst_coeff]
    · rw [AlgHom.comp_apply,subst_eig,subst_eig]
  exact DFunLike.congr_fun he P

end Contraction
end IsoComm.Chart.Row
