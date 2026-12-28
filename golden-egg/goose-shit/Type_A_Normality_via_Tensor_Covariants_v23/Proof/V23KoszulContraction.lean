import Proof.V23KoszulBasic

/-! # Exterior multiplication and the null-homotopy of a coordinate -/

noncomputable section
namespace IsoComm.V23.Koszul

variable {D ι M : Type} [CommRing D] [AddCommGroup M] [Module D M] {q : ℕ}

def wedge (i : ι) (q : ℕ) : Form D ι M q →ₗ[D] Form D ι M (q+1) where
  toFun z := AlternatingMap.alternatizeUncurryFin ((LinearMap.proj i).smulRight z)
  map_add' z w := by
    rw [← AlternatingMap.alternatizeUncurryFin_add]
    congr 1
    ext1
    exact smul_add _ _ _
  map_smul' c z := by
    rw [RingHom.id_apply, ← AlternatingMap.alternatizeUncurryFin_smul]
    congr 1
    ext1
    exact smul_comm _ _ _

lemma wedge_apply (i : ι) (z : Form D ι M q) (v : Fin (q+1) → ι → D) :
    wedge i q z v = ∑ j, (-1 : ℤ) ^ (j : Fin (q+1)).val • (v j i • z (j.removeNth v)) :=
  AlternatingMap.alternatizeUncurryFin_apply _ _

lemma wedge_post (i : ι) (u : Module.End D M) (z : Form D ι M q) :
    wedge i q (post q u z) = post (q+1) u (wedge i q z) := by
  apply AlternatingMap.ext
  intro v
  simp only [wedge_apply,post_apply,map_sum,map_zsmul,map_smul]

lemma curry_wedge (i : ι) (z : Form D ι M (q+1)) (x : ι → D) :
    (wedge i (q+1) z).curryLeft x = x i • z - wedge i q (z.curryLeft x) := by
  apply AlternatingMap.ext
  intro v
  have e (j : Fin (q+1)) :
      j.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (j.removeNth v) :=
    Fin.cons_comp_succ_succAbove x v j
  have e₀ : (0 : Fin (q+2)).removeNth (Matrix.vecCons x v) = v := by
    ext j
    simp [Fin.removeNth]
  rw [AlternatingMap.curryLeft_apply_apply,wedge_apply,Fin.sum_univ_succ,
    sub_apply,smul_apply,wedge_apply]
  simp only [e₀,e,Fin.val_zero,pow_zero,Matrix.cons_val_zero,one_smul,Fin.val_succ,
    Matrix.cons_val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,
    AlternatingMap.curryLeft_apply_apply,sub_eq_add_neg]

variable [Fintype ι] [DecidableEq ι] (δ : ι → Module.End D M)

lemma contraction (i : ι) (z : Form D ι M (q+1)) :
    diff δ (q+1) (wedge i (q+1) z) + wedge i q (diff δ q z) = post (q+1) (δ i) z := by
  change (∑ j, post (q+1) (δ j) ((wedge i (q+1) z).curryLeft (unit D j))) +
      wedge i q (∑ j, post q (δ j) (z.curryLeft (unit D j))) = _
  simp only [curry_wedge,map_sub,map_smul,Finset.sum_sub_distrib,map_sum,wedge_post,
    sub_add_cancel]
  rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj
    simp [unit, Pi.single_eq_of_ne hj.symm]
  · simp

lemma contraction_zero (i : ι) (z : Form D ι M 0) :
    diff δ 0 (wedge i 0 z) = post 0 (δ i) z := by
  apply AlternatingMap.ext
  intro v
  rw [diff_apply,post_apply,Finset.sum_eq_single i]
  · simp only [wedge_apply,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,
      Matrix.cons_val_zero,unit,Pi.single_eq_same,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact congrArg (fun w => δ i (z w)) (Subsingleton.elim _ _)
  · intro j _ hj
    simp [wedge_apply,unit,Pi.single_eq_of_ne hj.symm]
  · simp

lemma coordinate_boundary (i : ι) {z : Form D ι M (q+1)} (hz : diff δ q z = 0) :
    post (q+1) (δ i) z ∈ LinearMap.range (diff δ (q+1)) := by
  refine ⟨wedge i (q+1) z,?_⟩
  simpa only [hz,map_zero,add_zero] using contraction δ i z

end IsoComm.V23.Koszul
