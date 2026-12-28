import Proof.RowIndependent

/-!
# Translates and the pair equations on the top projected term
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Independent

variable {n r q d : ℕ} {S : Finset (Fin n)} {P : PolyR n r} {u : Fin q → Fin r}
  {z : Vector n}

lemma Multi.map (hp : Multi u P) (F : PolyR n r →ₐ[ℂ] PolyR n r) (φ : Fin n → Fin n)
    (hv : ∀ i j, F (v i j) = v i (φ j))
    (he : ∀ (G : Rows n r r) j, subst G (F (X (.inr j))) = F (X (.inr j))) :
    Multi u (F P) where
  linear i := by
    let g := subst (n := n) (double (u i))
    have h : g.comp F = F.comp g := by
      apply MvPolynomial.algHom_ext
      rintro (⟨k,j⟩|t)
      · change g (F (v k j)) = F (g (v k j))
        unfold g
        by_cases hk : k = u i <;> simp [hv,double,hk,map_ofNat]
      · unfold g; rw [AlgHom.comp_apply,AlgHom.comp_apply,subst_eig]
        exact he _ _
    exact (DFunLike.congr_fun h P).trans (by
      rw [AlgHom.comp_apply,show g P = P+P from hp.linear i,map_add])
  alt i j hij := by
    let g := subst (n := n) (exchange (u i) (u j))
    have h : g.comp F = F.comp g := by
      apply MvPolynomial.algHom_ext
      rintro (⟨k,l⟩|t)
      · change g (F (v k l)) = F (g (v k l))
        unfold g
        simp [hv,exchange]
      · unfold g; rw [AlgHom.comp_apply,AlgHom.comp_apply,subst_eig]
        exact he _ _
    exact (DFunLike.congr_fun h P).trans (by
      rw [AlgHom.comp_apply,show g P = -P from hp.alt i j hij,map_neg])

lemma Multi.shift (hp : Multi u P) (z : Vector n) : Multi u (Independent.shift z P) := by
  apply hp.map _ id (shift_v z)
  intro G t
  rw [shift_eigen,map_add,subst_eig]
  congr 1
  exact (subst G).commutes _

lemma Multi.rename (hp : Multi u P) (i j : Fin n) :
    Multi u (MvPolynomial.rename (Word.collapse i j) P) := by
  apply hp.map _ (CRT.merge (i,j))
  · intro k t; rw [v,rename_X];rfl
  rintro G (k|k) <;> simp [Word.collapse,xVar,yVar]

lemma Multi.smul (hp : Multi u P) (c : Coeff n) : Multi u (c • P) where
  linear i := by rw [subst_smul,hp.linear,smul_add]
  alt i j hij := by rw [subst_smul,hp.alt i j hij,smul_neg]

namespace Independent

lemma shift_weight {w : Fin n → ℕ} (z : Vector n)
    (hw : IsWeightedHomogeneous (columnWeight n r) P w) :
    IsWeightedHomogeneous (columnWeight n r) (shift z P) w := by
  apply weight_of_colRescale
  intro j
  let f := aeval (R := ℂ) (colRescale (r := r) j 2)
  have he : f.comp (shift z) = (shift z).comp f := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,k⟩|t)
    · change f (shift z (v a k)) = shift z (f (v a k))
      rw [shift_v,show f (v a k) = _ from aeval_X _ _]
      simp [colRescale,shift,shiftVar]
    · simp [f,colRescale,columnWeight,algebraMap_eq]
  change (f.comp (shift z)) P = _
  rw [he,AlgHom.comp_apply,show f P = _ from colRescale_of_weight hw j 2,map_mul,shift_C]

lemma collapse_shift (hz : Supported S z) {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S)
    (P : PolyR n r) :
    rename (Word.collapse i j) (shift z P) = shift z (rename (Word.collapse i j) P) := by
  have he : (rename (R := ℂ) (Word.collapse (r := r) i j)).comp (shift z) =
      (shift z).comp (rename (Word.collapse i j)) := by
    apply MvPolynomial.algHom_ext
    have hx : z (.inl j) = 0 := hz _ hj
    have hy : z (.inr j) = 0 := hz _ hj
    have hx' : z (.inl i) = 0 := hz _ hi
    have hy' : z (.inr i) = 0 := hz _ hi
    rintro (⟨a,k⟩|k|k) <;> by_cases h : k = j <;>
      simp [shift,shiftVar,Word.collapse,gVar,xVar,yVar,CRT.merge,h,hx,hy,hx',hy']
  exact DFunLike.congr_fun he P

end Independent
end IsoComm.Chart.Row
