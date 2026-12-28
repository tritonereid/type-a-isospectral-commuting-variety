import Proof.V19CxDen
import Proof.V19McKay
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A finite test for operator sections and clearing denominators in both transforms
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

open Cech

variable {J : Finset (Fin n)} {u : K n m} {F : Op n m}

lemma apply_smul (u : K n m) (F : Op n m) (x : K n m) :
    applyOp (u • F) x = u * applyOp F x := by
  simp only [applyOp,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma smul_op (hu : u ∈ ordered n m S) (hF : F ∈ operators S J) :
    u • F ∈ operators S J := by
  apply mem_ops.mpr
  intro p
  rw [apply_smul]
  exact mul_section hu (mem_ops.mp hF p)

/-- Polynomial tuples used to test all permutation coefficients simultaneously. -/
def orbitVector (p : R n m) : Orderings m → R n m := fun σ => qPoly σ p

def pair (F : Op n m) : (Orderings m → R n m) →ₗ[R n m] K n m where
  toFun v := ∑ σ, F σ * embed n m (v σ)
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by simp [Algebra.smul_def,Finset.mul_sum,mul_left_comm]

lemma pair_orbit (F : Op n m) (p : R n m) :
    pair F (orbitVector p) = applyOp F (embed n m p) := by
  simp only [pair,orbitVector,applyOp,perm_embed,LinearMap.coe_mk,AddHom.coe_mk]

lemma clear_op (hi : i ∈ S) (hF : F ∈ operators T J) :
    ∃ k : ℕ, den i S T ^ k • F ∈ operators S J := by
  let V := Set.range (@orbitVector n m)
  obtain ⟨B,hB,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R n m) V).mp
    (IsNoetherian.noetherian _)
  have h : ∀ v ∈ B, ∃ k : ℕ, den i S T ^ k * pair F v ∈ sections S J := by
    intro v hv
    obtain ⟨p,rfl⟩ := hB hv
    rw [pair_orbit]
    exact clear_section hi _ (mem_ops.mp hF p)
  choose! k hk using h
  let e := B.sup k
  let Y := (sections S J).comap (pair (den i S T ^ e • F))
  have hle : Submodule.span (R n m) V ≤ Y := by
    rw [he,Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe,show Y = _ from rfl,Submodule.mem_comap]
    obtain ⟨p,rfl⟩ := hB hv
    rw [pair_orbit,apply_smul,← pair_orbit]
    exact section_more (den_mem hi T) (hk _ hv) (Finset.le_sup hv)
  refine ⟨e,mem_ops.mpr fun p => ?_⟩
  rw [← pair_orbit]
  exact hle (Submodule.subset_span (Set.mem_range_self p))

variable {M : Type} [AddCommGroup M] [Module (K n m) M] [Module (R n m) M]

structure Regular (X : Cover (R n m) M (count n m)) : Prop where
  smul : ∀ {S} {u : K n m}, u ∈ ordered n m S → ∀ {x}, x ∈ X.sec S → u • x ∈ X.sec S
  clear : ∀ {S T i}, i ∈ S → ∀ {x}, x ∈ X.sec T →
    ∃ k : ℕ, den i S T ^ k • x ∈ X.sec S

theorem regular_plain (m : ℕ) (J : Finset (Fin n)) : Regular (plain m J) :=
  ⟨fun hu _ hx => mul_section hu hx, fun hi _ hx => clear_section hi J hx⟩

theorem regular_twist (m : ℕ) (J : Finset (Fin n)) : Regular (twist m J) :=
  ⟨fun hu _ hx => smul_op hu hx, fun hi _ hx => clear_op hi hx⟩

end IsoComm.V19.Hilb.Shrink
