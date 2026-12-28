import Proof.RowOrigins
import Proof.BasedLift

/-!
# Interpolating translations

Translations preserve the span of decorated products. Interpolation along
a translation expresses a translate by any coefficient polynomial using a
finite family of nonzero scalar translates.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial Matrix

variable {n r d : ℕ} {P : PolyR n r}

def translateXVar (u : PolyR n r) : VarsR n r → PolyR n r
  | .inl p => X (.inl p)
  | .inr (.inl i) => X (.inr (.inl i)) + u
  | .inr (.inr i) => X (.inr (.inr i))

def translateX (u : PolyR n r) : PolyR n r →ₐ[ℂ] PolyR n r := aeval (translateXVar u)

@[simp] theorem translateX_X (u : PolyR n r) (s : VarsR n r) :
    translateX u (X s) = translateXVar u s := aeval_X _ _

theorem translateX_det {u : PolyR n r} (hu : Generated 0 u) (rows : Fin n → Fin r)
    (a b : Fin n → ℕ) : Generated 1 (translateX u (detTerm rows a b)) := by
  let c : ∀ i, Fin (a i + 1) → PolyR n r :=
    fun i k => u ^ (a i - k.val) * ((a i).choose k.val : PolyR n r)
  have hc (i) (k : Fin (a i + 1)) : Generated 0 (c i k) := by
    refine (hu.pow_zero (a i - k.val)).mul (e := 0) (Q := ((a i).choose k.val : PolyR n r)) ?_
    simpa using (Generated.const (n := n) (r := r) (((a i).choose k.val : ℕ) : ℂ))
  have he := Generated.det_sum (ι := fun i => Fin (a i + 1))
    (fun i _ => rows i) (fun _ k => k.val) (fun i _ => b i) c hc
  rw [detTerm, AlgHom.map_det]
  convert he using 2
  apply Matrix.ext
  intro i j
  simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, map_mul, map_pow, translateX_X,
    translateXVar, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul, c]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem translateX_generated {d : ℕ} {u Q : PolyR n r} (h : Generated d Q)
    (hu : Generated 0 u) : Generated d (translateX u Q) := by
  induction h with
  | zero d => rw [_root_.map_zero]; exact .zero _
  | const c =>
    rw [show translateX u (C c) = C c from (translateX u).commutes c]
    exact .const _
  | add _ _ h k => rw [map_add]; exact h.add k
  | x i _ h => rw [map_mul, translateX_X]; exact h.mul ((Generated.varX i).add hu)
  | y i _ h => rw [map_mul, translateX_X]; exact h.y i
  | det rows a b _ h => rw [map_mul]; exact h.mul (translateX_det hu rows a b)

namespace Translation

def node (i : ℕ) := ((i+1 : ℕ) : ℂ)

lemma node_ne (i : ℕ) : node i ≠ 0 := by
  unfold node
  exact_mod_cast Nat.succ_ne_zero i

lemma node_injective : Function.Injective node := by
  intro i j h
  exact Nat.succ.inj (Nat.cast_injective (R := ℂ) h)

def basis (S : Finset ℕ) (i : ℕ) := Lagrange.basis S node i

theorem interpolate (F : Polynomial (PolyR n r)) :
    ∃ S : Finset ℕ, ∀ t : Coeff n, F.eval (includeCoeff r t) =
      ∑ i ∈ S, (basis S i).eval₂ C t • F.eval (C (node i)) := by
  let S := Finset.range (F.natDegree+1)
  refine ⟨S,fun t => ?_⟩
  apply MvPolynomial.funext
  intro z
  let φ := MvPolynomial.eval z
  let Q := F.map φ
  have hd : Q.degree < (S.card : WithBot ℕ) := by
    rw [show S.card = F.natDegree+1 by simp [S]]
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast Nat.lt_succ_of_le (Polynomial.natDegree_map_le (f := φ) (p := F))
  have he := congrArg (Polynomial.eval (φ (includeCoeff r t)))
    (Lagrange.eq_interpolate node_injective.injOn hd)
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at he
  have hb (i : ℕ) :
      φ (includeCoeff r ((basis S i).eval₂ C t)) = (basis S i).eval (φ (includeCoeff r t)) := by
    induction basis S i using Polynomial.induction_on' with
    | add _ _ ha hb => simp [ha,hb]
    | monomial k a =>
      simp [Polynomial.eval₂_monomial,Polynomial.eval_monomial,φ]
  have hn (i : ℕ) : Q.eval (node i) = φ (F.eval (C (node i))) := by
    rw [← Polynomial.eval_map_apply]
    simp [Q,φ]
  change φ (F.eval (includeCoeff r t)) = φ _
  rw [← Polynomial.eval_map_apply]
  change Q.eval _ = _
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hn, smul_eq, map_mul, hb, mul_comm]
  rfl

/-- A polynomial family that shifts selected variables by a common multiple. -/
structure Action (n r d : ℕ) where
  move : Coeff n → PolyR n r →ₐ[ℂ] PolyR n r
  direction : VarsR n r → PolyR n r
  formula : ∀ t i, move t (X i) = X i + includeCoeff r t * direction i
  stable : ∀ t (P : PolyR n r), Generated d P → Generated d (move t P)

def horizontal (n r d : ℕ) : Action n r d where
  move t := translateX (includeCoeff r t)
  direction
    | .inr (.inl _) => 1
    | _ => 0
  formula t := by rintro (z|i|j) <;> simp [translateXVar]
  stable _ _ hp := translateX_generated hp (coeff_generated _)

def vertical (n r d : ℕ) : Action n r d where
  move t := translateY (includeCoeff r t)
  direction
    | .inr (.inr _) => 1
    | _ => 0
  formula t := by rintro (z|i|j) <;> simp [translateYVar]
  stable _ _ hp := hp.translateY (coeff_generated _)

namespace Action

variable (A : Action n r d)

def shift (t : Coeff n) (P : generated n r d) : generated n r d :=
  ⟨A.move t P, A.stable _ _ P.property⟩

@[simp] lemma shift_add (t : Coeff n) (P Q : generated n r d) :
    A.shift t (P+Q) = A.shift t P + A.shift t Q := Subtype.ext (map_add _ _ _)

@[simp] lemma shift_zero (t : Coeff n) : A.shift t 0 = 0 := Subtype.ext (map_zero _)

@[simp] lemma zero_shift (P : generated n r d) : A.shift 0 P = P := by
  have he : A.move 0 = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [A.formula,map_zero,zero_mul,add_zero];rfl
  apply Subtype.ext
  exact DFunLike.congr_fun he P.val

theorem formula_sum (P : generated n r d) :
    ∃ S : Finset ℕ, ∀ t : Coeff n, A.shift t P =
      ∑ i ∈ S, (basis S i).eval₂ C t • A.shift (C (node i)) P := by
  let F := ray X A.direction P.val
  have he (t : Coeff n) : F.eval (includeCoeff r t) = A.move t P.val := by
    rw [show F = ray X A.direction P.val from rfl,eval_ray]
    have h : aeval (R := ℂ) (fun i => X i + includeCoeff r t * A.direction i) = A.move t := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X,A.formula]
    rw [h]
  obtain ⟨S,hS⟩ := interpolate F
  refine ⟨S,fun t => Subtype.ext ?_⟩
  have hn (i : ℕ) : F.eval (C (node i)) = A.move (C (node i)) P.val := by
    simpa only [Contraction.include_C] using he (C (node i))
  have h := hS t
  simp only [he,hn] at h
  simp only [Submodule.coe_sum, SetLike.val_smul]
  exact h

end Action
end Translation
end IsoComm.Chart.Row
