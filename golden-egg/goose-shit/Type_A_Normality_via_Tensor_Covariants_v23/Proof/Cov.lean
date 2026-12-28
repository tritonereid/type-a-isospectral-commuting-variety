import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Tensor covariants and the top of the matching complex

Write `A` for the coordinate ring and `N` for its normalization. The standard basis
of `V = kⁿ` gives a basis of `V^⊗m` indexed by words of length `m`. The action on
functions is by pullback along the inverse. The equivariance equation for a
matrix `T` is therefore `g^⊗m (ρ g T) = T g^⊗m`.

The differential into degree `m+1` is a linear map of direct sums. Expand
polynomials at a matched output in the monomial basis. A basis monomial at the
unique matched edge acts by an insertion, with sign determined by the output.
The terminal cohomology is the cokernel. We prove the normality implication
of §2 from its vanishing, descent in tensor degree zero, and entry spanning.
-/

noncomputable section
open Matrix
namespace IsoComm.Cov

abbrev Word (n m : ℕ) := Fin m → Fin n
abbrev Tensor (n m : ℕ) (N : Type*) := Matrix (Word n m) (Word n m) N
abbrev Action (n : ℕ) (k N : Type*) [Field k] [CommRing N] [Algebra k N] :=
  GL (Fin n) k →* (N ≃ₐ[k] N)

variable {n m : ℕ} {k N : Type*} [Field k] [CommRing N] [Algebra k N]

/-- Matrix of a tensor power in the pure tensor basis. -/
def power (U : Matrix (Fin n) (Fin n) N) (m : ℕ) : Tensor n m N :=
  Matrix.of fun o i => ∏ s, U (o s) (i s)

@[simp] theorem power_apply (U : Matrix (Fin n) (Fin n) N)
    (m : ℕ) (o i : Word n m) : power U m o i = ∏ s, U (o s) (i s) := rfl

/-- Tensor a map with a matrix, inserting the latter at input `i` and output `o`. -/
def insertAt (o i : Fin (m+1)) (P : Matrix (Fin n) (Fin n) N)
    (T : Tensor n m N) : Tensor n (m+1) N :=
  Matrix.of fun v w => P (v o) (w i) * T (o.removeNth v) (i.removeNth w)

@[simp] theorem insertAt_apply (o i : Fin (m+1)) (P : Matrix (Fin n) (Fin n) N)
    (T : Tensor n m N) (v w : Word n (m+1)) :
    insertAt o i P T v w = P (v o) (w i) * T (o.removeNth v) (i.removeNth w) := rfl

/-- Composing insertions at a common middle slot composes their two factors. -/
theorem insertAt_mul (o p i : Fin (m+1)) (P Q : Matrix (Fin n) (Fin n) N)
    (T S : Tensor n m N) :
    insertAt o p P T * insertAt p i Q S = insertAt o i (P * Q) (T * S) := by
  ext v w
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin n) p),
    Fintype.sum_prod_type, insertAt_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.insertNthEquiv_apply, insertAt_apply, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth]
  exact mul_mul_mul_comm _ _ _ _

theorem power_succ (o : Fin (m+1)) (U : Matrix (Fin n) (Fin n) N) :
    power U (m+1) = insertAt o o U (power U m) := by
  ext v w
  exact Fin.prod_univ_succAbove (fun j => U (v j) (w j)) o

theorem map_insertAt (a : N ≃ₐ[k] N) (o i : Fin (m+1))
    (P : Matrix (Fin n) (Fin n) N) (T : Tensor n m N) :
    a.mapMatrix (insertAt o i P T) = insertAt o i (a.mapMatrix P) (a.mapMatrix T) := by
  ext v w
  exact map_mul a _ _

variable (ρ : Action n k N)

/-- The covariants in tensor degree `m` form a vector space. -/
def space (m : ℕ) : Submodule k (Tensor n m N) where
  carrier := { T | ∀ g : GL (Fin n) k,
    power ((algebraMap k N).mapMatrix g.val) m * (ρ g).mapMatrix T =
    T * power ((algebraMap k N).mapMatrix g.val) m }
  zero_mem' := by intro g; rw [map_zero, mul_zero, zero_mul]
  add_mem' := by
    intro T S hT hS g
    rw [map_add, mul_add, add_mul, hT g, hS g]
  smul_mem' := by
    intro c T hT g
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hT g]

/-- The ordinary one-input equivariance equation. -/
def Equivariant (P : Matrix (Fin n) (Fin n) N) : Prop :=
  ∀ g : GL (Fin n) k, (algebraMap k N).mapMatrix g.val * (ρ g).mapMatrix P =
    P * (algebraMap k N).mapMatrix g.val

variable {ρ}

theorem Equivariant.mul {P Q : Matrix (Fin n) (Fin n) N}
    (hP : Equivariant ρ P) (hQ : Equivariant ρ Q) : Equivariant ρ (P * Q) := by
  intro g
  rw [map_mul, ← mul_assoc, hP g, mul_assoc, hQ g, mul_assoc]

theorem Equivariant.pow {P : Matrix (Fin n) (Fin n) N}
    (hP : Equivariant ρ P) (a : ℕ) : Equivariant ρ (P ^ a) := by
  induction a with
  | zero => intro g; rw [pow_zero, map_one, mul_one, one_mul]
  | succ a ih => rw [pow_succ]; exact ih.mul hP

/-- Inserting an equivariant matrix preserves equivariance. -/
theorem insertAt_mem (o i : Fin (m+1)) {P : Matrix (Fin n) (Fin n) N}
    (hP : Equivariant ρ P) {T : Tensor n m N} (hT : T ∈ space ρ m) :
    insertAt o i P T ∈ space ρ (m+1) := by
  intro g
  rw [map_insertAt]
  conv_lhs => rw [power_succ o, insertAt_mul]
  conv_rhs => rw [power_succ i, insertAt_mul]
  rw [hP g, hT g]

/-- One edge of the last differential before including its orientation sign. -/
def insertLinear (o i : Fin (m+1)) {P : Matrix (Fin n) (Fin n) N}
    (hP : Equivariant ρ P) : space ρ m →ₗ[k] space ρ (m+1) where
  toFun T := ⟨insertAt o i P T.val, insertAt_mem o i hP T.property⟩
  map_add' T S := by
    apply Subtype.ext
    ext v w
    exact mul_add _ _ _
  map_smul' c T := by
    apply Subtype.ext
    ext v w
    exact mul_smul_comm _ _ _

/-- In degree `m` of the complex on `m+1` letters, one edge remains.
The last two coordinates index its monomial in the output variables. -/
structure Edge (m : ℕ) where
  outSlot : Fin (m+1)
  inSlot : Fin (m+1)
  xDegree : ℕ
  yDegree : ℕ

variable {X Y : Matrix (Fin n) (Fin n) N}
variable (hx : Equivariant ρ X) (hy : Equivariant ρ Y)

/-- The signed map corresponding to deletion of an edge.
The sign moves the new output from the wedge's left end to its ordered position. -/
def edgeMap (e : Edge m) : space ρ m →ₗ[k] space ρ (m+1) :=
  (-1 : k) ^ e.outSlot.val • insertLinear e.outSlot e.inSlot
    ((hx.pow e.xDegree).mul (hy.pow e.yDegree))

/-- The full last differential, with finite support in edge and monomial. -/
def lastMap (m : ℕ) : (Edge m →₀ space ρ m) →ₗ[k] space ρ (m+1) :=
  Finsupp.lsum k (edgeMap hx hy)

@[simp] theorem lastMap_single (e : Edge m) (T : space ρ m) :
    lastMap hx hy m (Finsupp.single e T) = edgeMap hx hy e T :=
  Finsupp.lsum_single k _ _ _

/-- The top cohomology of the matching complex on `m+1` letters. -/
abbrev TopCohomology (m : ℕ) := (space ρ (m+1)) ⧸ LinearMap.range (lastMap hx hy m)

theorem vanishing_iff (m : ℕ) :
    Subsingleton (TopCohomology hx hy m) ↔ Function.Surjective (lastMap hx hy m) :=
  Submodule.Quotient.subsingleton_iff.trans LinearMap.range_eq_top

/-- Entries of a degree-zero covariant are invariant functions. -/
theorem fixed_of_zero (T : space ρ 0) (v w : Word n 0) (g : GL (Fin n) k) :
    ρ g (T.val v w) = T.val v w := by
  have h := congrFun (congrFun (T.property g) v) w
  simpa [Matrix.mul_apply, power, Subsingleton.elim (default : Word n 0) v,
    Subsingleton.elim w v] using h

/-- All coefficients in all tensor degrees, with the `GL` condition imposed. -/
def entries (ρ : Action n k N) : Set N :=
  { x | ∃ (m : ℕ) (T : space ρ m) (v w : Word n m), T.val v w = x }

/-- The spanning statement in §1, separately from the geometric assertions. -/
def EntrySpanning (ρ : Action n k N) : Prop := Submodule.span k (entries ρ) = ⊤

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra A N] [IsScalarTower k A N]

/-- Degree-zero requirement, weaker than the graph-ring identification of Lemma 1.2. -/
def InvariantDescent (ρ : Action n k N) (A : Type*) [CommRing A] [Algebra A N] : Prop :=
  ∀ f : N, (∀ g, ρ g f = f) → ∃ a : A, algebraMap A N a = f

/-- Each coefficient of a matrix over the original ring lies in its image. -/
theorem mem_image (P : Matrix (Fin n) (Fin n) A) (v w : Fin n) :
    (algebraMap A N).mapMatrix P v w ∈ (IsScalarTower.toAlgHom k A N).range :=
  ⟨P v w, rfl⟩

/-- If the two coordinates descend, so do all matrix coefficients of insertions. -/
theorem coefficients_descend
    (hX : ∃ U : Matrix (Fin n) (Fin n) A, (algebraMap A N).mapMatrix U = X)
    (hY : ∃ U : Matrix (Fin n) (Fin n) A, (algebraMap A N).mapMatrix U = Y)
    (h₀ : InvariantDescent ρ A) (hvan : ∀ m, Subsingleton (TopCohomology hx hy m))
    (m : ℕ) (T : space ρ m) (v w : Word n m) :
    T.val v w ∈ (IsScalarTower.toAlgHom k A N).range := by
  induction m with
  | zero => exact h₀ _ (fixed_of_zero T v w)
  | succ m ih =>
    obtain ⟨z, rfl⟩ := (vanishing_iff hx hy m).mp (hvan m) T
    induction z using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Subalgebra.zero_mem _
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ ih₁ ih₂
    | single e S =>
      rw [lastMap_single]
      change ((-1 : k) ^ e.outSlot.val) •
        ((X ^ e.xDegree * Y ^ e.yDegree) (v e.outSlot) (w e.inSlot) *
          S.val (e.outSlot.removeNth v) (e.inSlot.removeNth w)) ∈ _
      apply Subalgebra.smul_mem
      refine Subalgebra.mul_mem _ ?_ (ih S _ _)
      obtain ⟨U, rfl⟩ := hX
      obtain ⟨V, rfl⟩ := hY
      rw [← map_pow, ← map_pow, ← map_mul]
      exact mem_image _ _ _

/-- The top-cohomology criterion for normality in the proof of Theorem 1.1.

Here `K` can be any fraction field, and `N` can be any realization of the
integral closure of `A` in `K`. The hypotheses are explicit. -/
theorem normal_of_vanishing
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra N K] [IsScalarTower A N K] [IsIntegralClosure N A K]
    (hX : ∃ U : Matrix (Fin n) (Fin n) A, (algebraMap A N).mapMatrix U = X)
    (hY : ∃ U : Matrix (Fin n) (Fin n) A, (algebraMap A N).mapMatrix U = Y)
    (hs : EntrySpanning ρ) (h₀ : InvariantDescent ρ A)
    (hvan : ∀ m, Subsingleton (TopCohomology hx hy m)) : IsIntegrallyClosed A := by
  have hle : Submodule.span k (entries ρ) ≤ (IsScalarTower.toAlgHom k A N).range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,T,v,w,rfl⟩
    exact coefficients_descend hx hy hX hY h₀ hvan m T v w
  rw [show Submodule.span k (entries ρ) = ⊤ from hs] at hle
  refine (isIntegrallyClosed_iff K).mpr ?_
  intro z hz
  obtain ⟨f, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := N)).mp hz
  obtain ⟨a, ha⟩ : ∃ a : A, algebraMap A N a = f := hle (Submodule.mem_top (x := f))
  refine ⟨a, ?_⟩
  rw [← ha, IsScalarTower.algebraMap_apply A N K]

end IsoComm.Cov
