import Proof.V19Ideal

/-!
# Rational operators for the dual Procesi factor

The inclusion in the rational skew group algebra keeps all restriction
maps literal. A sum ∑ Fσ σ is regular with values in a product of universal
ideals if and only if evaluation on every polynomial has that property.
The equivalence with linear maps on the whole Procesi algebra is proved
in V19OperatorEquiv.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Equiv
open scoped Classical

abbrev Op (n m : ℕ) := Orderings m → K n m

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {J : Finset (Fin n)}

def applyOp (F : Op n m) (x : K n m) : K n m :=
  ∑ σ, F σ * perm n σ x

lemma applyOp_add (F : Op n m) (x y : K n m) :
    applyOp F (x+y) = applyOp F x + applyOp F y := by
  simp only [applyOp,map_add,mul_add,Finset.sum_add_distrib]

lemma applyOp_fixed (F : Op n m) {x : K n m} (hx : fixed x) (y : K n m) :
    applyOp F (x*y) = x * applyOp F y := by
  unfold fixed at hx
  simp only [applyOp,map_mul,hx,Finset.mul_sum,mul_left_comm x]

lemma applyOp_one (F : Op n m) : applyOp F 1 = ∑ σ, F σ := by
  simp [applyOp]

def moment (x : K n m) : Op n m →ₗ[R n m] K n m where
  toFun F := applyOp F x
  map_add' F G := by simp [applyOp,add_mul,Finset.sum_add_distrib]
  map_smul' a F := by simp [applyOp,Algebra.smul_def,Finset.mul_sum,mul_assoc]

@[simp] lemma moment_apply (x : K n m) (F : Op n m) : moment x F = applyOp F x := rfl

/-- Regular operators, using polynomial tests on the input. -/
def operators (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    Submodule (R n m) (Op n m) :=
  ⨅ p : R n m, (sections S J).comap (moment (embed n m p))

lemma mem_ops {F : Op n m} :
    F ∈ operators S J ↔ ∀ p : R n m, applyOp F (embed n m p) ∈ sections S J := by
  rw [operators,Submodule.mem_iInf]
  rfl

lemma operators_mono (h : S ⊆ T) : operators S J ≤ operators T J :=
  fun _ hF => mem_ops.mpr fun p => sections_mono h (mem_ops.mp hF p)

def pre (x : K n m) : Op n m →ₗ[R n m] Op n m where
  toFun F σ := F σ * perm n σ x
  map_add' F G := by funext σ; simp [add_mul]
  map_smul' a F := by funext σ; simp

@[simp] lemma pre_apply (x : K n m) (F : Op n m) (σ : Orderings m) :
    pre x F σ = F σ * perm n σ x := rfl

lemma apply_pre (F : Op n m) (x y : K n m) :
    applyOp (pre x F) y = applyOp F (x*y) := by
  simp only [applyOp,pre_apply,map_mul,mul_assoc]

/-- Testing polynomial inputs suffices on a ratio chart. -/
theorem mem_ops_iff {F : Op n m} :
    F ∈ operators S J ↔ ∀ x ∈ ordered n m S, applyOp F x ∈ sections S J := by
  refine ⟨fun hF x hx => ?_,fun h => mem_ops.mpr fun p => h _ (poly_mem _ p)⟩
  have h : ∀ F ∈ operators S J, ∀ p : R n m, applyOp F (x * embed n m p) ∈ sections S J := by
    induction hx using Algebra.adjoin_induction with
    | mem _ hm =>
      obtain ⟨i,hi,b,rfl⟩ := hm
      intro F hF p
      rw [applyOp_fixed _ (ratio_fixed b _)]
      exact mul_section (ratio_mem b hi) (mem_ops.mp hF p)
    | algebraMap a =>
      intro F hF p
      rw [← map_mul]
      exact mem_ops.mp hF _
    | add a b _ _ ha hb =>
      intro F hF p
      rw [add_mul,applyOp_add]
      exact add_mem (ha F hF p) (hb F hF p)
    | mul a b _ _ ha hb =>
      intro F hF p
      rw [mul_assoc,← apply_pre]
      apply hb
      exact mem_ops.mpr fun q => by rw [apply_pre]; exact ha F hF q
  simpa only [map_one,mul_one] using h F hF 1

end IsoComm.V19.Hilb
