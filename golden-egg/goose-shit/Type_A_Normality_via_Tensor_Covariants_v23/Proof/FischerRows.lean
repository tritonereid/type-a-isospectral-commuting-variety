import Proof.FischerProj
import Proof.ThreeWeight
import Proof.RowOps
import Proof.BasedGrade
import Proof.DetCriterion

/-!
# Comparing interpolation in different numbers of rows

Any interpolation result in the square case implies the result for all row
counts. Restriction to a row subspace is adjoint to the transposed conjugate
substitution. A residual orthogonal to all decorated products restricts to
zero whenever interpolation holds in the smaller ambient space.
-/

noncomputable section
namespace IsoComm.Chart

open MvPolynomial Matrix Fischer
open scoped ComplexConjugate

variable {n r s d : ℕ}

namespace FischerRows

def block (L : Fin r → Fin s → ℂ) : VarsR n r → VarsR n s → ℂ
  | .inl (i,j), .inl (a,b) => if j = b then L i a else 0
  | .inr s, .inr t => if s = t then 1 else 0
  | _, _ => 0

def act (L : Fin r → Fin s → ℂ) : PolyR n r →ₐ[ℂ] PolyR n s := linearSub (block L)

@[simp] theorem act_entry (L : Fin r → Fin s → ℂ) (i : Fin r) (j : Fin n) :
    act L (X (.inl (i,j))) = ∑ a, C (L i a) * X (.inl (a,j)) := by
  simp [act,Fintype.sum_sum_type,Fintype.sum_prod_type,block,apply_ite C,
    Algebra.smul_def,algebraMap_eq,ite_mul]

@[simp] theorem act_eig (L : Fin r → Fin s → ℂ) (u : Fin n ⊕ Fin n) :
    act L (X (.inr u)) = X (.inr u) := by
  rw [act,linearSub_X,Fintype.sum_sum_type]
  simp [block,ite_smul]

theorem act_adjoint (L : Fin r → Fin s → ℂ) (P : PolyR n r) (Q : PolyR n s) :
    form (act L P) Q = form P (act (fun i j => conj (L j i)) Q) := by
  have he : (fun t s => conj (block (n := n) L s t)) = block (fun i j => conj (L j i)) := by
    funext t s
    rcases t with ⟨a,b⟩|u <;> rcases s with ⟨i,j⟩|v <;> simp [block,eq_comm,apply_ite (conj : ℂ → ℂ)]
  rw [act,adjoint,he]; rfl

def rowsAct (L : Fin r → Fin s → ℂ) : Row.Rows n r s := fun i j => ∑ a, C (L i a) * Row.v a j

def rowsExpansion (L : Fin r → Fin s → ℂ) : Row.Expansion (rowsAct (n := n) L) (Fin s) where
  index := fun _ i => i
  a := fun _ _ => 0
  b := fun _ _ => 0
  c := fun i a => C (L i a)
  gen := fun _ _ => Generated.const _
  eq := by intro i j; simp [rowsAct]

variable {P : PolyR n r}

theorem act_generated (L : Fin r → Fin s → ℂ) (h : Generated d P) : Generated d (act L P) := by
  have he : act L = Row.subst (rowsAct (n := n) L) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|s)
    · rw [act_entry]; exact (Row.subst_v (rowsAct L) i j).symm
    · rw [act_eig,Row.subst_eig]
  rw [he]
  exact (rowsExpansion L).generated h

theorem act_weight (L : Fin r → Fin s → ℂ) (h : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) :
    IsWeightedHomogeneous (columnWeight n s) (act L P) (fun _ => d) := by
  apply Three.weighted_map _ h
  rintro (⟨i,j⟩|s)
  · rw [act_entry]
    apply IsWeightedHomogeneous.sum
    intro a _
    have hg := (isWeightedHomogeneous_C (columnWeight n s) (L i a)).mul
      (isWeightedHomogeneous_X ℂ (columnWeight n s) (.inl (a,j)))
    rw [zero_add] at hg
    exact hg
  · rw [act_eig]; exact isWeightedHomogeneous_X _ _ _

set_option maxHeartbeats 500000 in
theorem act_pair (L : Fin r → Fin s → ℂ) (h : PairDivisible d P) : PairDivisible d (act L P) := by
  intro i j hij g a b c u v
  let g' : Matrix (Fin r) (Fin n) ℂ := Matrix.of L * g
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


def values (g : Matrix (Fin r) (Fin n) ℂ) (z : Fin n ⊕ Fin n → ℂ) : VarsR n r → ℂ :=
  Sum.elim (Function.uncurry g) z

theorem eval_act (L : Fin r → Fin s → ℂ) (g : Matrix (Fin s) (Fin n) ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (P : PolyR n r) :
    eval (values g z) (act L P) = eval (values (Matrix.of L * g) z) P := by
  have he : (aeval (R := ℂ) (values g z)).comp (act L) =
      aeval (values (Matrix.of L * g) z) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|u)
    · simp [values,Function.uncurry,Matrix.mul_apply]
    · simp [values]
  rw [← aeval_eq_eval,← AlgHom.comp_apply,he,aeval_eq_eval]

theorem project (P : PolyR n r) (d : ℕ) :
    ∃ Q, Generated d (P-Q) ∧ ∀ R, Generated d R → form Q R = 0 := by
  have hc (m : ℕ) (Q : PolyR n r) (h : Generated d Q) :
      Generated d (weightedHomogeneousComponent (fun _ => 1) m Q) := by
    have he : (fun _ : VarsR n r => 1) = Chart.rowWeight (fun _ => 1) 1 (1 : ℕ) := by
      funext u; rcases u with ⟨i,j⟩|(_|_) <;> rfl
    rw [he]; exact h.component _ _ _ _
  exact residual_of_pred (Generated d) (.zero _) Generated.add (fun c _ h => h.smul c) hc P

theorem project_restrict {Q : PolyR n r} (hg : Generated d (P-Q))
    (ho : ∀ R, Generated d R → form Q R = 0) (L : Fin r → Fin s → ℂ)
    (h : Generated d (act L P)) : act L Q = 0 := by
  have h' : Generated d (act L Q) := by simpa using h.sub (act_generated L hg)
  apply Fischer.definite
  rw [act_adjoint]
  exact ho _ (act_generated _ h')

theorem span_of_factor (hf : ∀ M : Matrix (Fin r) (Fin n) ℂ,
      ∃ (L : Fin r → Fin s → ℂ) (g : Matrix (Fin s) (Fin n) ℂ), Matrix.of L * g = M)
    (h : ∀ L : Fin r → Fin s → ℂ, Generated d (act L P)) : Generated d P := by
  obtain ⟨Q,hg,ho⟩ := project P d
  have hz : Q = 0 := by
    apply MvPolynomial.funext
    intro v
    let M := Matrix.of fun i j => v (.inl (i,j))
    obtain ⟨L,g,he⟩ := hf M
    have hv : values (Matrix.of L * g) (fun t => v (.inr t)) = v := by
      rw [he]
      funext u; rcases u with ⟨i,j⟩|t <;> rfl
    rw [map_zero,← hv,← eval_act,project_restrict hg ho L (h L),map_zero]
  simpa [hz] using hg

end FischerRows

open FischerRows

theorem Interpolation.of_factor (h : Interpolation n s d)
    (hf : ∀ M : Matrix (Fin r) (Fin n) ℂ,
      ∃ (L : Fin r → Fin s → ℂ) (g : Matrix (Fin s) (Fin n) ℂ), Matrix.of L * g = M) :
    Interpolation n r d := by
  intro P hw hp
  apply span_of_factor hf
  intro L
  exact h _ (act_weight L hw) (act_pair L hp)

/-- A square interpolation theorem suffices for all numbers of rows. -/
theorem Interpolation.rows (h : Interpolation n n d) (r : ℕ) : Interpolation n r d :=
  h.of_factor fun M => ⟨M,1,Matrix.mul_one _⟩

theorem interpolation_all_rows_iff (n d : ℕ) :
    (∀ r, Interpolation n r d) ↔ Interpolation n n d :=
  ⟨fun h => h n,fun h => h.rows⟩

end IsoComm.Chart
