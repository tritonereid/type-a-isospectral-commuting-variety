import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A cyclic operator in every centralizer

View an endomorphism x as the action of X on its polynomial module. The PID
structure theorem realizes this module as a finite product of primary cyclic
modules. Translating the generator of each factor to a different eigenvalue
makes their product cyclic, by the Chinese remainder theorem. Multiplication
by this generator commutes with x.
-/

noncomputable section
open Polynomial
namespace IsoComm

variable {K : Type*} [Field K]

/-- A vector generates the whole space under polynomial expressions in an operator. -/
def CyclicVector {V : Type*} [AddCommGroup V] [Module K V]
    (q : Module.End K V) (v : V) : Prop :=
  ∀ w : V, ∃ p : K[X], aeval q p v = w

lemma commute_aeval {A : Type*} [Ring A] [Algebra K A] {a b : A} (hab : Commute a b)
    (p : K[X]) : Commute a (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n r =>
    rw [aeval_monomial]
    exact Commute.mul_right (Algebra.commutes r a).symm (hab.pow_right n)

/-- The centralizer of a cyclic endomorphism consists of polynomials in it. -/
theorem polynomial_of_cyclic {V : Type*} [AddCommGroup V] [Module K V]
    {q x : Module.End K V} {v : V} (hq : CyclicVector q v) (hx : Commute x q) :
    ∃ p : K[X], aeval q p = x := by
  obtain ⟨p, hp⟩ := hq (x v)
  refine ⟨p, ?_⟩
  apply LinearMap.ext
  intro w
  obtain ⟨r, rfl⟩ := hq w
  have hpr := (Commute.all p r).map (aeval q)
  rw [← mul_apply_eq_comp, hpr.eq, mul_apply_eq_comp, hp, ← mul_apply_eq_comp,
    ← (commute_aeval hx r).eq, mul_apply_eq_comp]

namespace Cyclic

/-- CRT for separately monogenic algebras with distinct primary eigenvalues. -/
private theorem pi_surj {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] (z : ∀ i, A i)
    (c : ι → K) (hc : Function.Injective c) (e : ι → ℕ)
    (hs : ∀ i, Function.Surjective (aeval (z i) : K[X] →ₐ[K] A i))
    (hz : ∀ i, aeval (z i) ((X - C (c i)) ^ e i) = 0) :
    Function.Surjective (aeval z : K[X] →ₐ[K] (∀ i, A i)) := by
  intro w
  choose p hp using fun i => hs i (w i)
  let I (i : ι) := Ideal.span {(X - C (c i)) ^ e i}
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
      ((pairwise_coprime_X_sub_C hc hij).pow)
  obtain ⟨f, hf⟩ := Ideal.pi_quotient_surjective hI (fun i => Ideal.Quotient.mk (I i) (p i))
  refine ⟨f, ?_⟩
  funext i
  have hd : (X - C (c i)) ^ e i ∣ f - p i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hf i))
  obtain ⟨u,hu⟩ := hd
  have he : aeval (z i) f = aeval (z i) (p i) := by
    rw [← sub_eq_zero, ← map_sub, hu, map_mul, hz, zero_mul]
  change Pi.evalAlgHom K A i (aeval z f) = _
  rw [← aeval_algHom_apply]
  exact he.trans (hp i)

/-- Choose a centered generator of each polynomial quotient and prescribe its
new eigenvalue independently. -/
private theorem primary_generator [IsAlgClosed K] (p : K[X]) (hp : Irreducible p)
    (e : ℕ) (c : K) :
    ∃ z : K[X] ⧸ Ideal.span {p ^ e},
      Function.Surjective (aeval z : K[X] →ₐ[K] _) ∧
      aeval z ((X - C c) ^ e) = 0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (degree_pos_of_irreducible hp).ne'
  have hd : p ∣ X - C a := (irreducible_X_sub_C a).dvd_symm hp (dvd_iff_isRoot.mpr ha)
  let I : Ideal K[X] := Ideal.span {p ^ e}
  let f := Ideal.Quotient.mkₐ K I
  let z := f (X - C a + C c)
  have hs : aeval z (X - C c + C a) = f X := by
    rw [show z = f (X - C a + C c) from rfl, aeval_algHom_apply, map_add, map_sub,
      aeval_X, aeval_C, aeval_C, ← C_eq_algebraMap, ← C_eq_algebraMap,
      add_sub_cancel_right, sub_add_cancel]
  refine ⟨z, ?_, ?_⟩
  · intro w
    obtain ⟨u, hu⟩ := Ideal.Quotient.mkₐ_surjective K I w
    refine ⟨u.comp (X - C c + C a), ?_⟩
    rw [aeval_comp, hs, aeval_algHom_apply, aeval_X_left_apply]
    exact hu
  · rw [show z = f (X - C a + C c) from rfl, aeval_algHom_apply, map_pow, map_sub,
      aeval_X, aeval_C, ← C_eq_algebraMap, add_sub_cancel_right]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hd e))

private theorem of_algebra {V A : Type*} [AddCommGroup V] [Module K V]
    [CommRing A] [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    (x : Module.End K V) (f : Module.AEval' x ≃ₗ[K[X]] A) (z : A)
    (hz : Function.Surjective (aeval z : K[X] →ₐ[K] A)) :
    ∃ (q : Module.End K V) (v : V), Commute x q ∧ CyclicVector q v := by
  let u : V ≃ₗ[K] A := (Module.AEval'.of x).trans (f.restrictScalars K)
  let F := (u.symm.conjAlgEquiv K).toAlgHom.comp (Algebra.lmul K A)
  have hF (a : A) (v : V) : F a v = u.symm (a * u v) := rfl
  have hx : F (algebraMap K[X] A X) = x := by
    apply LinearMap.ext
    intro v
    rw [hF, ← Algebra.smul_def, LinearEquiv.symm_apply_eq]
    change X • f (Module.AEval'.of x v) = f (Module.AEval'.of x (x v))
    rw [← map_smul, Module.AEval'.X_smul_of]
  refine ⟨F z, u.symm 1, ?_, ?_⟩
  · rw [← hx]
    exact (Commute.all _ _).map F
  · intro w
    obtain ⟨p,hp⟩ := hz (u w)
    refine ⟨p, ?_⟩
    rw [aeval_algHom_apply, hp, hF, u.apply_symm_apply, mul_one, u.symm_apply_apply]

end Cyclic

theorem exists_cyclic_commuting [Infinite K] [IsAlgClosed K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (x : Module.End K V) :
    ∃ (q : Module.End K V) (v : V), Commute x q ∧ CyclicVector q v := by
  classical
  have ht : Module.IsTorsion K[X] (Module.AEval' x) :=
    Module.AEval.isTorsion_of_finiteDimensional K V x
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  let A (i : ι) := K[X] ⧸ Ideal.span {p i ^ e i}
  let c (i : ι) : K := Infinite.natEmbedding K (Fintype.equivFin ι i).val
  have hc : Function.Injective c :=
    (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  choose z hs hz using fun i => Cyclic.primary_generator (p i) (hp i) (e i) (c i)
  let u : Module.AEval' x ≃ₗ[K[X]] (∀ i, A i) :=
    f.trans (DirectSum.linearEquivFunOnFintype K[X] ι A)
  exact Cyclic.of_algebra x u z (Cyclic.pi_surj (A := A) z c hc e hs hz)

open Matrix

variable {n : ℕ}

/-- Matrix version of a cyclic vector, phrased directly in columns. -/
def CyclicColumn (q : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Prop :=
  ∀ w : Fin n → K, ∃ p : K[X], (aeval q p) *ᵥ v = w

theorem cyclicColumn_iff (q : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    CyclicColumn q v ↔ CyclicVector (Matrix.toLinAlgEquiv' q) v := by
  simp only [CyclicColumn, CyclicVector, aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]

theorem matrix_polynomial_of_cyclic {q x : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    (hq : CyclicColumn q v) (hx : Commute x q) : ∃ p : K[X], aeval q p = x := by
  obtain ⟨p,hp⟩ := polynomial_of_cyclic ((cyclicColumn_iff q v).mp hq)
    (hx.map Matrix.toLinAlgEquiv')
  exact ⟨p, Matrix.toLinAlgEquiv'.injective (by rw [← aeval_algHom_apply, hp])⟩

theorem exists_matrix_cyclic_commuting [Infinite K] [IsAlgClosed K]
    (x : Matrix (Fin n) (Fin n) K) :
    ∃ q v, Commute x q ∧ CyclicColumn q v := by
  obtain ⟨q,v,hq,hv⟩ := exists_cyclic_commuting (Matrix.toLinAlgEquiv' x)
  refine ⟨Matrix.toLinAlgEquiv'.symm q, v, ?_, ?_⟩
  · simpa only [AlgEquiv.symm_apply_apply] using hq.map Matrix.toLinAlgEquiv'.symm
  · rw [cyclicColumn_iff, AlgEquiv.apply_symm_apply]
    exact hv

end IsoComm
