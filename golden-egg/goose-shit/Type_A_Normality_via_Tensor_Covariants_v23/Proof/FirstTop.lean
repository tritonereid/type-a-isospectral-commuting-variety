import Proof.Graph

/-!
# Unconditional vanishing in the one-input case

Restriction identifies the diagonal of a one-input covariant with a polynomial
on the union of one-output graphs. A monomial lifts to one edge in the matching
complex, and equality after restriction implies equality globally.
-/

noncomputable section
open Matrix
namespace IsoComm
namespace Diag

open Cov
variable {n : ℕ}

theorem view_x (p : Param n) :
    (atPoint p).mapMatrix (Xnorm n) = Matrix.diagonal p.2.1 := by
  ext i j
  change atPoint p (algebraMap (Coord n) (Norm n) (Xmat n i j)) = _
  rw [atPoint_base]
  change x (1,p.2) i j = _
  simp only [x, inv_one, Units.val_one, one_mul, mul_one]

theorem view_y (p : Param n) :
    (atPoint p).mapMatrix (Ynorm n) = Matrix.diagonal p.2.2 := by
  ext i j
  change atPoint p (algebraMap (Coord n) (Norm n) (Ymat n i j)) = _
  rw [atPoint_base]
  change y (1,p.2) i j = _
  simp only [y, inv_one, Units.val_one, one_mul, mul_one]

theorem eval_monomial (p : Param n) (i : Fin n) (a b : ℕ) :
    atPoint p ((Xnorm n ^ a * Ynorm n ^ b) i i) =
      p.2.1 i ^ a * p.2.2 i ^ b := by
  change (atPoint p).mapMatrix (Xnorm n ^ a * Ynorm n ^ b) i i = _
  rw [map_mul, map_pow, map_pow, view_x, view_y, Matrix.diagonal_pow,
    Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  simp

/-- A fixed coefficient is a tensor covariant with no input or output. -/
def constant (a : Coord n) (ha : ∀ g, actCoord g a = a) : TensorCov n 0 :=
  ⟨Matrix.of fun _ _ => algebraMap (Coord n) (Norm n) a, by
    intro g
    refine Matrix.ext fun v w => ?_
    simp [Matrix.mul_apply, AlgEquiv.mapMatrix_apply, rho_base, ha]⟩

def diagonalValue (T : TensorCov n 1) (p : Param n) (i : Fin n) :=
  view p T (word i) (word i)

abbrev differential (n : ℕ) := lastMap (X_equivariant n) (Y_equivariant n) 0

theorem monomial_lift (A : Coord n) (hA : ∀ g, actCoord g A = A) (a b : ℕ)
    (p : Param n) (i : Fin n) :
    diagonalValue (differential n (Finsupp.single (Edge.mk 0 0 a b) (constant A hA))) p i =
      (p.2.1 i ^ a * p.2.2 i ^ b) * A.val (1,p.2) := by
  unfold differential diagonalValue
  rw [lastMap_single, view_apply]
  change atPoint p (((-1 : ℂ) ^ 0) •
    ((Xnorm n ^ a * Ynorm n ^ b) i i * algebraMap (Coord n) (Norm n) A)) = _
  rw [pow_zero, one_smul, map_mul, eval_monomial, atPoint_base]

theorem Terms.lift {F : Param n → Fin n → ℂ} (h : Terms F) :
    ∃ z : Edge 0 →₀ TensorCov n 0, diagonalValue (differential n z) = F := by
  induction h with
  | term hf a b =>
    obtain ⟨A,hA,hf⟩ := hf.lift
    refine ⟨Finsupp.single (Edge.mk 0 0 a b) (constant A hA), ?_⟩
    funext p i
    rw [monomial_lift, hf]
  | add _ _ h₁ h₂ =>
    obtain ⟨z,rfl⟩ := h₁
    obtain ⟨w,rfl⟩ := h₂
    refine ⟨z+w, ?_⟩
    rw [map_add]
    funext p i
    exact map_add (atPoint p) _ _

theorem graph_of_one (T : TensorCov n 1) : Graph (diagonalValue T) :=
  interpolate (fun i => base_specialization (T.val (word i) (word i))) (collision T)

theorem diagonalValue_injective : Function.Injective (diagonalValue (n := n)) := by
  intro T S e
  apply view_injective
  intro p
  ext v w
  by_cases h : v = w
  · subst w
    have hv : v = word (v 0) := funext fun i => congrArg v (Subsingleton.elim i _)
    rw [hv]
    exact congrFun (congrFun e p) _
  · rw [view_one_diag T p v w h, view_one_diag S p v w h]

/-- The identification with the reduced union as an equality of function sets. -/
theorem one_graph :
    Set.range (diagonalValue (n := n)) = {F | Graph F} := by
  ext F
  constructor
  · rintro ⟨T,rfl⟩
    exact graph_of_one T
  · intro h
    obtain ⟨z,he⟩ := (Graph.terms h).lift
    exact ⟨_, he⟩

end Diag

/-- The last differential is surjective on one letter, with no geometric hypotheses. -/
theorem first_top (n : ℕ) : Subsingleton (Top n 0) := by
  apply (Cov.vanishing_iff (X_equivariant n) (Y_equivariant n) 0).mpr
  intro T
  obtain ⟨z,he⟩ := (Diag.graph_of_one T).terms.lift
  exact ⟨z, Diag.diagonalValue_injective he⟩

end IsoComm
