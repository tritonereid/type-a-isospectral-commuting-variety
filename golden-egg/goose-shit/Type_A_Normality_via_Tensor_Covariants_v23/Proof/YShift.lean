import Proof.PairLift

/-!
# Isolating the difference of the y-coordinates

On writing `yⱼ = yᵢ + Yⱼ`, the desired divisibility becomes a lower bound
on the exponent of `Yⱼ`. Shifting acts separately on each y-coefficient.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart
variable {n r : ℕ}

def plusY (i j : Fin n) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun k => if k = j then X i + X j else X k

def minusY (i j : Fin n) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun k => if k = j then X j - X i else X k

def shiftY (i j : Fin n) : PolyR n r →ₐ[ℂ] PolyR n r :=
  aeval fun s => if s = yVar j then X (yVar i) + X (yVar j) else X s

@[simp] theorem plusY_X (i j k : Fin n) :
    plusY i j (X k) = if k = j then X i + X j else X k := aeval_X _ _

@[simp] theorem minusY_X (i j k : Fin n) :
    minusY i j (X k) = if k = j then X j - X i else X k := aeval_X _ _

@[simp] theorem shiftY_X (i j : Fin n) (s : VarsR n r) :
    shiftY i j (X s) = if s = yVar j then X (yVar i) + X (yVar j) else X s := aeval_X _ _

theorem minus_plus {i j : Fin n} (h : i ≠ j) (P : MvPolynomial (Fin n) ℂ) :
    minusY i j (plusY i j P) = P := by
  have he : (minusY i j).comp (plusY i j) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : k = j <;> simp [hk,h]
  exact DFunLike.congr_fun he P

private theorem subst_y (k : Fin n) :
    Project.substVar (yEmbedding n r) (yVar k) = C (X k) :=
  Project.subst_in (yEmbedding n r) k

private theorem subst_x (k : Fin n) :
    Project.substVar (yEmbedding n r) (xVar k) = X (xVar k) :=
  Project.subst_out _ (by rintro ⟨l,hl⟩; cases hl)

private theorem subst_g (a : Fin r) (k : Fin n) :
    Project.substVar (yEmbedding n r) (gVar a k) = X (gVar a k) :=
  Project.subst_out _ (by rintro ⟨l,hl⟩; cases hl)

private theorem subst_shiftY (i j : Fin n) (P : PolyR n r) :
    Project.substPoly (yEmbedding n r) (shiftY i j P) =
      MvPolynomial.map (plusY i j).toRingHom (Project.substPoly (yEmbedding n r) P) := by
  let e := yEmbedding n r
  have hs (s : VarsR n r) : Project.substPoly e (X s) = Project.substVar e s :=
    aeval_X _ _
  have hv (s : VarsR n r) : Project.substPoly e (shiftY i j (X s)) =
      MvPolynomial.map (plusY i j).toRingHom (Project.substPoly e (X s)) := by
    rw [shiftY_X]
    rcases s with ⟨a,k⟩ | (k|k)
    · change Project.substPoly e (if gVar a k = yVar j then _ else X (gVar a k)) =
        MvPolynomial.map (plusY i j).toRingHom (Project.substPoly e (X (gVar a k)))
      rw [ite_eq_right (by intro h; cases h), hs, subst_g, MvPolynomial.map_X]
    · change Project.substPoly e (if xVar k = yVar j then _ else X (xVar k)) =
        MvPolynomial.map (plusY i j).toRingHom (Project.substPoly e (X (xVar k)))
      rw [ite_eq_right (by intro h; cases h), hs, subst_x, MvPolynomial.map_X]
    · change Project.substPoly e (if yVar k = yVar j then _ else X (yVar k)) =
        MvPolynomial.map (plusY i j).toRingHom (Project.substPoly e (X (yVar k)))
      by_cases hk : k = j
      · subst k
        rw [ite_eq_left rfl, map_add, hs, hs, subst_y, subst_y, MvPolynomial.map_C]
        simp
      · have hn : (yVar k : VarsR n r) ≠ yVar j := by simpa [yVar] using hk
        rw [ite_eq_right hn, hs, subst_y, MvPolynomial.map_C]
        simp [hk]
  induction P using MvPolynomial.induction_on with
  | C z =>
    simp only [shiftY, Project.substPoly, aeval_C, algebraMap_eq, algebraMap_apply,
      MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, plusY]
  | add _ _ hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X _ s hP => rw [map_mul, map_mul, hP, hv s, map_mul, map_mul]

theorem yCoeff_shiftY (i j : Fin n) (m : VarsR n r →₀ ℕ) (P : PolyR n r) :
    yCoeff m (shiftY i j P) = plusY i j (yCoeff m P) := by
  unfold yCoeff Project.block
  rw [subst_shiftY, coeff_map]
  rfl

def yExp (m : VarsR n r →₀ ℕ) := Project.inside (yEmbedding n r) m

@[simp] theorem yExp_apply (m : VarsR n r →₀ ℕ) (k : Fin n) : yExp m k = m (yVar k) := rfl

@[simp] theorem withY_self (m : VarsR n r →₀ ℕ) : withY m (yExp m) = m := by
  ext s
  rcases s with ⟨a,k⟩ | (k | k) <;> simp [yVar]

theorem shiftY_source {i j : Fin n} {P : PolyR n r} {m : VarsR n r →₀ ℕ}
    (hm : m ∈ (shiftY i j P).support) :
    ∃ β, withY m β ∈ P.support := by
  have hne : (yCoeff m (shiftY i j P)).coeff (yExp m) ≠ 0 := by
    rw [coeff_yCoeff, withY_self]
    exact mem_support_iff.mp hm
  rw [yCoeff_shiftY] at hne
  by_contra! hn
  have h0 : yCoeff m P = 0 := by
    apply MvPolynomial.ext
    intro β
    rw [coeff_yCoeff, AddMonoidAlgebra.coeff_zero, zero_apply]
    exact not_ne_iff.mp (fun h => hn β (mem_support_iff.mpr h))
  exact hne (by rw [h0, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply])

end IsoComm.Chart
