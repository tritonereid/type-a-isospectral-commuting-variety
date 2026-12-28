import Proof.RowWedge
import Proof.TwoColumn

/-!
# Polarization in an ordinary row

Replace a row A by A+tZ and keep the coefficient of t. This is precisely
the degree-one component in the new colour Z. It thus preserves the span
of decorated products and commutes with changes of the auxiliary colours.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r s q d : ℕ}

def castRows : Rows n r (r+1) := fun i j => v i.castSucc j

def shiftRows (a : Fin r) : Rows n r (r+1) :=
  fun i j => if i = a then v i.castSucc j + v (Fin.last r) j else v i.castSucc j

def shiftExpansion (a : Fin r) : Expansion (shiftRows (n := n) a) Bool where
  index i k := if k then i.castSucc else Fin.last r
  a _ _ := 0
  b _ _ := 0
  c i k := if k then 1 else if i = a then 1 else 0
  gen := by
    intro i k
    cases k
    · by_cases h : i = a
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact .one
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact .zero _
    · exact .one
  eq i j := by by_cases h : i = a <;> simp [shiftRows,h]

/-- Move a single row about a general base substitution. -/
def path (a : Fin r) (f : Rows n r s) (z : Fin n → PolyR n s) :
    VarsR n r → Polynomial (PolyR n s)
  | .inl (i,j) => if i = a then Polynomial.C (f i j) + Polynomial.X * Polynomial.C (z j)
    else Polynomial.C (f i j)
  | .inr t => Polynomial.C (X (.inr t))

def polar (a : Fin r) (P : PolyR n r) : PolyR n (r+1) :=
  (aeval (path a castRows (v (Fin.last r))) P).coeff 1

/-- Naturality of the polarization with respect to an arbitrary choice
of the old rows and the direction. -/
theorem subst_polar (a : Fin r) (f : Rows n (r+1) s) (P : PolyR n r) :
    subst f (polar a P) =
      (aeval (path a (fun i => f i.castSucc) (f (Fin.last r))) P).coeff 1 := by
  let φ := (subst f).toRingHom
  have he : Polynomial.map φ (aeval (path a castRows (v (Fin.last r))) P) =
      aeval (path a (fun i => f i.castSucc) (f (Fin.last r))) P := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.map_C, aeval_C,
        Polynomial.algebraMap_apply, algebraMap_eq]
      change Polynomial.C (subst f (C c)) = _
      rw [subst, aeval_C, algebraMap_eq]
    | add P Q hp hq => rw [map_add, Polynomial.map_add, hp, hq, map_add]
    | mul_X P t hp =>
      rw [map_mul, Polynomial.map_mul, hp, map_mul, aeval_X, aeval_X]
      refine congrArg (fun z => aeval (R := ℂ) (path a (fun i => f i.castSucc) (f (Fin.last r))) P * z) ?_
      rcases t with ⟨i,j⟩|t
      · by_cases h : i = a <;> simp [path, h, φ, castRows]
      · simp [path, φ]
  rw [← he, Polynomial.coeff_map]
  rfl

lemma scale_component {σ : Type*} (w : σ → ℕ) (P : MvPolynomial σ ℂ) (k : ℕ) :
    (IsoComm.TwoColumn.scale w P).coeff k = weightedHomogeneousComponent w k P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
  | monomial m a =>
    rw [TwoColumn.scale_monomial, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w m a rfl
    split
    · subst k; exact hm.weightedHomogeneousComponent_same.symm
    · rename_i h; exact (hm.weightedHomogeneousComponent_ne _ h).symm

lemma polar_eq (a : Fin r) (P : PolyR n r) :
    polar a P = project n r 1 (subst (shiftRows a) P) := by
  let w := rowWeight (n := n) (Fin.last r)
  have he : aeval (R := ℂ) (path a (castRows (n := n)) (v (Fin.last r))) =
      (TwoColumn.scale w).comp (subst (shiftRows a)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · rw [aeval_X, AlgHom.comp_apply]
      change path _ _ _ _ = TwoColumn.scale w (subst (shiftRows a) (v i j))
      rw [subst_v]
      by_cases h : i = a <;>
        simp [path, castRows, shiftRows, h, TwoColumn.scale, w, v, rowWeight,
          Fin.castSucc_ne_last]
    · rw [aeval_X, AlgHom.comp_apply, subst_eig]
      simp [path, TwoColumn.scale, w, rowWeight]
  rw [polar, he, AlgHom.comp_apply, scale_component]
  change _ = weightedHomogeneousComponent (auxWeight n r 1) 1 (subst (shiftRows a) P)
  apply MvPolynomial.ext
  intro m
  have hw : Finsupp.weight (auxWeight n r 1) m = 1 ↔ Finsupp.weight w m = 1 := by
    constructor
    · intro h
      have h' := congrFun h (Fin.last 0)
      rw [aux_weight, Fin.natAdd_last] at h'
      exact h'
    · intro h
      funext i
      rw [Subsingleton.elim i (Fin.last 0), aux_weight, Fin.natAdd_last]
      exact h
  simp only [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent, hw]

theorem polar_generated (a : Fin r) {P : PolyR n r} (hP : Generated d P) :
    Generated d (polar a P) := by
  rw [polar_eq]
  exact project_generated ((shiftExpansion a).generated hP)

theorem polar_last (a : Fin r) (P : PolyR n r) :
    subst (double (Fin.last r)) (polar a P) = polar a P + polar a P := by
  rw [polar_eq]
  have h := project_linear (r := r) (q := 1) (subst (shiftRows a) P) (Fin.last 0)
  rw [Fin.natAdd_last] at h
  exact h

theorem polar_double (a i : Fin r) (hai : i ≠ a) (P : PolyR n r) :
    subst (double i.castSucc) (polar a P) = polar a (subst (double i) P) := by
  rw [subst_polar, polar]
  have he : aeval (R := ℂ) (path a (fun k => double (n := n) i.castSucc k.castSucc)
      (double i.castSucc (Fin.last r))) =
      (aeval (path a castRows (v (Fin.last r)))).comp (subst (double i)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|z)
    · rw [aeval_X, AlgHom.comp_apply]
      change path _ _ _ _ = aeval _ (subst (double i) (v k j))
      rw [subst_v]
      by_cases h : k = i
      · subst k; simp [double, v, path, castRows, hai, map_ofNat]
      · simp [double, v, path, castRows, h, Ne.symm (Fin.castSucc_ne_last i)]
    · rw [aeval_X, AlgHom.comp_apply, subst_eig, aeval_X]; rfl
  rw [he, AlgHom.comp_apply]

theorem polar_exchange (a i k : Fin r) (hi : i ≠ a) (hk : k ≠ a) (P : PolyR n r) :
    subst (exchange i.castSucc k.castSucc) (polar a P) =
      polar a (subst (exchange i k) P) := by
  rw [subst_polar, polar]
  have he : aeval (R := ℂ) (path a
      (fun j => exchange (n := n) i.castSucc k.castSucc j.castSucc)
      (exchange i.castSucc k.castSucc (Fin.last r))) =
      (aeval (path a castRows (v (Fin.last r)))).comp (subst (exchange i k)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨l,j⟩|z)
    · rw [aeval_X, AlgHom.comp_apply]
      change path _ _ _ _ = aeval _ (subst (exchange i k) (v l j))
      rw [subst_v]
      have hla : Equiv.swap i k l = a ↔ l = a := by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hi.symm hk.symm]
      simp [path, castRows, exchange, v, hla,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.castSucc_ne_last i))
          (Ne.symm (Fin.castSucc_ne_last k)), (Fin.castSucc_injective r).swap_apply i k l]
    · rw [aeval_X, AlgHom.comp_apply, subst_eig, aeval_X]; rfl
  rw [he, AlgHom.comp_apply]

theorem Form.polar {P : PolyR n r} {u : Fin q → Fin r} {a : Fin r}
    (hp : Form d u P) (ha : ∀ i, u i ≠ a) :
    Form d (Fin.castSucc ∘ u) (Row.polar a P) where
  generated := polar_generated _ hp.generated
  linear i := by
    rw [Function.comp_apply, polar_double a _ (ha i), hp.linear]
    simp only [Row.polar, map_add, Polynomial.coeff_add]
  alt i j hij := by
    rw [Function.comp_apply, Function.comp_apply, polar_exchange a _ _ (ha i) (ha j),
      hp.alt i j hij]
    simp only [Row.polar, map_neg, Polynomial.coeff_neg]

end IsoComm.Chart.Row
