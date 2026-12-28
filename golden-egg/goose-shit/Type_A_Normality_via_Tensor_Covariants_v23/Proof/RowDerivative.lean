import Proof.RowCross

/-!
# The contraction identity on cycles

Differentiating the equation obtained by closing one old slot turns
the transpositions in the alternating extension into the other summands
of the derivative of the affine path.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Equiv

variable {n r q d : ℕ} {P : PolyR n r}

lemma slope_neg_direction {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (B D : σ → A) (P : MvPolynomial σ ℂ) :
    slope B (-D) P = - slope B D P := by
  simpa only [neg_smul, one_smul, neg_one_mul] using slope_smul_direction B D (-1 : A) P

namespace Contraction

variable (H : Contraction n) (s : ℂ) (f : Frame r q)

lemma ray_rel (Z : Fin n → PolyR n r) (j : Fin n) :
    ray (base (H.T s f)) (H.tangent f Z) (rel f.a f.b j) =
      Polynomial.C (includeCoeff r (H.M s j) * rel f.a f.b j) +
        Polynomial.X * Polynomial.C (includeCoeff r (H.L j) * Z j) := by
  rw [← H.T_relation s f j]
  simp only [rel, map_sub, map_mul, subst_v, subst_x, subst_y]
  simp [v, x, y, ray, base, tangent, oneRow, direction, f.ne, f.ne.symm, L, line]
  ring

lemma ray_plug (i : Fin q) :
    (ray (base (H.T s f)) (H.tangent f (v (f.u i)))).comp (subst (f.plug i)) =
      ray (base (H.plugged s f i)) (H.tangent f (v (f.u i)) + H.slot f i) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨k,j⟩|z)
  · rw [AlgHom.comp_apply]
    change ray _ _ (subst _ (v k j)) = _
    rw [subst_v, Frame.plug]
    by_cases h : k = f.u i
    · subst k
      rw [ite_eq_left rfl, H.ray_rel]
      simp [ray, base, plugged, tangent, slot, oneRow, direction, f.left i, f.right i]
    · simp [ray, base, plugged, slot, oneRow, direction, v, h]
  · simp [ray, base, tangent, slot, oneRow, direction]

lemma slope_plug (i : Fin q) (hl : subst (double (f.u i)) P = P + P) :
    slope (base (H.plugged s f i)) (H.slot f i) P =
      slope (base (H.T s f)) (H.slot f i) P := by
  rw [slot, slope_linear_row _ _ _ _ hl, slope_linear_row _ _ _ _ hl]
  congr 2
  funext k j
  by_cases hk : k = f.u i <;> simp [plugged, hk]

lemma slope_cross (i : Fin q) (hl : subst (double (f.u i)) P = P + P)
    (hz : subst (f.plug i) P = 0) :
    slope (base (H.plugged s f i)) (H.tangent f (v (f.u i))) P =
      - slope (base (H.T s f)) (H.slot f i) P := by
  have he : slope (base (H.plugged s f i)) (H.tangent f (v (f.u i)) + H.slot f i) P = 0 := by
    rw [slope, ← H.ray_plug, AlgHom.comp_apply, hz, map_zero, Polynomial.coeff_zero]
  rw [slope_add_direction, H.slope_plug s f i hl] at he
  exact eq_neg_of_add_eq_zero_left he

/-- The derivative of the family is the negative differential of a
polarized alternating extension on cycles. -/
theorem step_derivative (hp : Form d f.u P) (hz : ∀ i, subst (f.plug i) P = 0) :
    subst (relation f.a f.b) (H.step s f P) =
      - (H.family f P).derivative.eval (C s) := by
  rw [step, wedge, map_sub, map_sum, subst_main, family, ray_derivative, path_base,
    velocity, slope_neg_direction, neg_neg, slope_add_direction, slope_sum_direction]
  have he (i : Fin q) := (H.subst_cross s f i P).trans (H.slope_cross s f i (hp.linear i) (hz i))
  simp only [Function.comp_apply, he, Finset.sum_neg_distrib, sub_neg_eq_add]

end Contraction
end IsoComm.Chart.Row
