import Proof.ThreeRestriction
import Proof.BasedGrade
import Proof.Products

/-!
# Linear substitutions in the three rows

Conjugate transpose is the adjoint for the Fischer form. Thus the orthogonal
complement of products of decorated determinants is stable under every row
substitution, including singular substitutions.
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Chart Fischer Matrix
open scoped ComplexConjugate

abbrev Mat := Fin 3 → Fin 3 → ℂ

def block (L : Mat) : VarsR 3 3 → VarsR 3 3 → ℂ
  | .inl (i,j), .inl (a,b) => if j = b then L i a else 0
  | .inr s, .inr t => if s = t then 1 else 0
  | _, _ => 0

def act (L : Mat) : H →ₐ[ℂ] H := linearSub (block L)

@[simp] theorem act_entry (L : Mat) (i j : Fin 3) :
    act L (X (.inl (i,j))) = ∑ a, C (L i a) * X (.inl (a,j)) := by
  simp [act,Fintype.sum_sum_type,Fintype.sum_prod_type,block,apply_ite C,
    Algebra.smul_def,algebraMap_eq,ite_mul]

@[simp] theorem act_eig (L : Mat) (s : Fin 3 ⊕ Fin 3) :
    act L (X (.inr s)) = X (.inr s) := by
  rw [act,linearSub_X,Fintype.sum_sum_type]
  simp [block,ite_smul]

theorem act_adjoint (L : Mat) (P Q : H) :
    form (act L P) Q = form P (act (fun i j => conj (L j i)) Q) := by
  have he : (fun t s => conj (block L s t)) = block (fun i j => conj (L j i)) := by
    funext t s
    rcases t with ⟨a,b⟩|u <;> rcases s with ⟨i,j⟩|v <;> simp [block,eq_comm,apply_ite (conj : ℂ → ℂ)]
  rw [act,adjoint,he]; rfl

def rowsAct (L : Mat) : Row.Rows 3 3 3 := fun i j => ∑ a, C (L i a) * Row.v a j

def rowsExpansion (L : Mat) : Row.Expansion (rowsAct L) (Fin 3) where
  index := fun _ i => i
  a := fun _ _ => 0
  b := fun _ _ => 0
  c := fun i a => C (L i a)
  gen := fun _ _ => Generated.const _
  eq := by intro i j; simp [rowsAct]

variable {d : ℕ} {P Q : H}

theorem act_generated (L : Mat) (h : Generated d P) : Generated d (act L P) := by
  have he : act L = Row.subst (rowsAct L) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|s)
    · rw [act_entry]; exact (Row.subst_v (rowsAct L) i j).symm
    · rw [act_eig,Row.subst_eig]
  rw [he]
  exact (rowsExpansion L).generated h

theorem SlotDegree.act (L : Mat) (h : SlotDegree d P) : SlotDegree d (Three.act L P) := by
  apply weighted_map _ h
  rintro (⟨i,j⟩|s)
  · rw [act_entry]
    apply IsWeightedHomogeneous.sum
    intro a _
    have hg := (isWeightedHomogeneous_C (columnWeight 3 3) (L i a)).mul
      (isWeightedHomogeneous_X ℂ (columnWeight 3 3) (.inl (a,j)))
    rw [zero_add] at hg
    exact hg
  · rw [act_eig]; exact isWeightedHomogeneous_X _ _ _

set_option maxHeartbeats 500000 in
theorem act_pair (L : Mat) (h : PairDivisible d P) : PairDivisible d (act L P) := by
  intro i j hij g a b c u v
  let g' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of L * g
  have he : (aeval (R := ℂ) (pairVar i j g a b c u v)).comp (act L) =
      aeval (pairVar i j g' a b c u v) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨s,k⟩|z)
    · rw [AlgHom.comp_apply,act_entry,map_sum,aeval_X]
      by_cases hk : k = j
      · simp only [pairVar,hk,↓reduceIte,map_mul,aeval_C,aeval_X,
          Polynomial.algebraMap_eq,g',Matrix.mul_apply,Matrix.of_apply,map_sum,
          Finset.mul_sum,mul_add,Finset.sum_add_distrib]
        apply congrArg₂ (· + ·)
        · exact Finset.sum_congr rfl fun a _ => by ring
        · exact Finset.sum_congr rfl fun a _ => by ring
      · simp [pairVar,hk,g',Matrix.mul_apply,Polynomial.algebraMap_eq]
    · rw [AlgHom.comp_apply,act_eig,aeval_X,aeval_X]
      cases z <;> rfl
  rw [pairPolynomial,← AlgHom.comp_apply,he]
  exact h i j hij g' a b c u v

theorem generated_good (h : Generated d P) : SlotDegree d P ∧ PairDivisible d P := by
  obtain ⟨a,ha⟩ := h.representative
  have hc : Cleared (algebraMap (Coord 3) (Norm 3) a) d P := by
    intro p; rw [chartValue_base,ha]
  exact ⟨hc.homogeneous,hc.pair⟩

structure Residual (d : ℕ) (P : H) : Prop where
  column : SlotDegree d P
  pair : PairDivisible d P
  orth : ∀ Q, Generated d Q → form P Q = 0

theorem Residual.act (L : Mat) (h : Residual d P) : Residual d (Three.act L P) where
  column := h.column.act L
  pair := act_pair L h.pair
  orth Q hQ := by rw [act_adjoint,h.orth _ (act_generated _ hQ)]

theorem Residual.sub (h : Residual d P) (k : Residual d Q) : Residual d (P-Q) where
  column := IsWeightedHomogeneous.sub h.column k.column
  pair := by
    intro i j hij g a b c u v
    rw [pairPolynomial,map_sub]
    exact dvd_sub (h.pair i j hij g a b c u v) (k.pair i j hij g a b c u v)
  orth R hR := by rw [sub_left,h.orth R hR,k.orth R hR,sub_zero]

theorem Residual.scale (c : ℂ) (h : Residual d P) : Residual d (C c * P) where
  column := by simpa [SlotDegree] using (isWeightedHomogeneous_C (columnWeight 3 3) c).mul h.column
  pair := by
    intro i j hij g a b z u v
    rw [pairPolynomial,map_mul]
    exact dvd_mul_of_dvd_right (h.pair i j hij g a b z u v) _
  orth R hR := by rw [C_mul',smul_left,h.orth R hR,mul_zero]

theorem Residual.not_generated (h : Residual d P) (hne : P ≠ 0) : ¬ Generated d P :=
  fun hg => hne (Fischer.definite (h.orth _ hg))

theorem residual_exists (hw : SlotDegree d P) (hp : PairDivisible d P)
    (hn : ¬ Generated d P) : ∃ Q, Q ≠ 0 ∧ Residual d Q := by
  have hc (m : ℕ) (Q : H) (h : Generated d Q) :
      Generated d (weightedHomogeneousComponent (fun _ => 1) m Q) := by
    have he : (fun _ : VarsR 3 3 => 1) = Chart.rowWeight (fun _ => 1) 1 (1 : ℕ) := by
      funext s; rcases s with ⟨i,j⟩|(_|_) <;> rfl
    rw [he]; exact h.component _ _ _ _
  obtain ⟨Q,hQ,ho⟩ := residual_of_pred (Generated d) (.zero _) Generated.add
    (fun c _ h => h.smul c) hc P
  obtain ⟨hw',hp'⟩ := generated_good hQ
  refine ⟨Q,fun e => hn (by simpa [e] using hQ),?_,?_,ho⟩
  · simpa [SlotDegree] using IsWeightedHomogeneous.sub hw hw'
  · intro i j hij g a b c u v
    have h := dvd_sub (hp i j hij g a b c u v) (hp' i j hij g a b c u v)
    simpa [pairPolynomial] using h

end IsoComm.Three
