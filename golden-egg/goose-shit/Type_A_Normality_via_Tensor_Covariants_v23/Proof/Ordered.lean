import Proof.LiftPair
import Proof.Pencil

/-!
# Complex points of the reduced ordered closure

Permuting the common eigenbasis does not change the pair. This acts on the
coordinate ring and changes the ordering of the joint spectrum. Together
with lying-over and uniqueness of the multiset this identifies the complex
points of the closure, including the nondiagonalizable pairs.
-/

noncomputable section
open Matrix
namespace IsoComm.Density

variable {n : ℕ}

/-- Permute the columns of a frame and the rows of its inverse. -/
def reorderBasis (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) ℂ) : GL (Fin n) ℂ where
  val := g.val.submatrix id σ
  inv := (g⁻¹).val.submatrix σ id
  val_inv := by rw [submatrix_mul_equiv, g.mul_inv, submatrix_id_id]
  inv_val := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, g.inv_mul, submatrix_one_equiv]

theorem reorder_diag (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) ℂ) (a : Fin n → ℂ) :
    diagHom (reorderBasis σ g) (a ∘ σ) = diagHom g a := by
  change g.val.submatrix id σ * diagonal (a ∘ σ) * (g⁻¹).val.submatrix σ id = _
  rw [← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  rfl

def reorder (σ : Equiv.Perm (Fin n)) (p : Param n) : Param n :=
  (reorderBasis σ p.1, p.2.1 ∘ σ, p.2.2 ∘ σ)

theorem x_reorder (σ : Equiv.Perm (Fin n)) (p : Param n) : x (reorder σ p) = x p :=
  reorder_diag σ p.1 p.2.1

theorem y_reorder (σ : Equiv.Perm (Fin n)) (p : Param n) : y (reorder σ p) = y p :=
  reorder_diag σ p.1 p.2.2

private theorem reorder_mem (σ : Equiv.Perm (Fin n)) (f : Coord n) :
    (f.val ∘ reorder σ) ∈ Coord n := by
  induction f using coord_induction with
  | xEntry i j =>
    change (fun p => x (reorder σ p) i j) ∈ Coord n
    simp only [x_reorder]
    exact (Xmat n i j).property
  | yEntry i j =>
    change (fun p => y (reorder σ p) i j) ∈ Coord n
    simp only [y_reorder]
    exact (Ymat n i j).property
  | a i => exact (eigA (σ i)).property
  | b i => exact (eigB (σ i)).property
  | scalar r => exact (Coord n).algebraMap_mem r
  | add _ _ hx hy => exact (Coord n).add_mem hx hy
  | mul _ _ hx hy => exact (Coord n).mul_mem hx hy

def reorderPull (σ : Equiv.Perm (Fin n)) : Coord n →ₐ[ℂ] Coord n where
  toFun f := ⟨f.val ∘ reorder σ, reorder_mem σ f⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem reorder_X (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    reorderPull σ (Xmat n i j) = Xmat n i j :=
  Subtype.ext (funext fun p => congrArg (fun A => A i j) (x_reorder σ p))

theorem reorder_Y (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    reorderPull σ (Ymat n i j) = Ymat n i j :=
  Subtype.ext (funext fun p => congrArg (fun A => A i j) (y_reorder σ p))

theorem ordered_lift {A B : Sq n} {a b : Fin n → ℂ}
    (hAB : Commute A B) (h : JointSpectrum A B a b) :
    ∃ φ : Coord n →ₐ[ℂ] ℂ,
      φ.mapMatrix (Xmat n) = A ∧ φ.mapMatrix (Ymat n) = B ∧
      (∀ i, φ (eigA i) = a i) ∧ (∀ i, φ (eigB i) = b i) := by
  obtain ⟨φ,hX,hY⟩ := lift_commuting hAB
  have h' : JointSpectrum A B (fun i => φ (eigA i)) (fun i => φ (eigB i)) := by
    intro u v
    rw [← hX, ← hY]
    exact charpoly_point φ u v
  obtain ⟨σ,hσ⟩ := h.perm h'
  refine ⟨φ.comp (reorderPull σ), ?_, ?_, fun i => (hσ i).1, fun i => (hσ i).2⟩
  · rw [← hX]
    ext i j
    exact congrArg φ (reorder_X σ i j)
  · rw [← hY]
    ext i j
    exact congrArg φ (reorder_Y σ i j)

theorem commute_diagonalized (p : Param n) : Commute (x p) (y p) :=
  (Commute.all p.2.1 p.2.2).map (diagHom p.1)

theorem joint_diagonalized (p : Param n) : JointSpectrum (x p) (y p) p.2.1 p.2.2 :=
  charpoly_point (value p)

theorem commute_universal (n : ℕ) : Commute (Xmat n) (Ymat n) := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext p
  change ((value p).mapMatrix (Xmat n * Ymat n)) i j =
    ((value p).mapMatrix (Ymat n * Xmat n)) i j
  rw [map_mul, map_mul]
  exact congrArg (fun A => A i j) (commute_diagonalized p).eq

/-- Intrinsic identification of the complex points of the closure. -/
theorem point_iff {A B : Sq n} {a b : Fin n → ℂ} :
    (∃ φ : Coord n →ₐ[ℂ] ℂ, φ.mapMatrix (Xmat n) = A ∧ φ.mapMatrix (Ymat n) = B ∧
      (∀ i, φ (eigA i) = a i) ∧ (∀ i, φ (eigB i) = b i)) ↔
    Commute A B ∧ JointSpectrum A B a b := by
  constructor
  · rintro ⟨φ,rfl,rfl,ha,hb⟩
    refine ⟨(commute_universal n).map φ.mapMatrix, ?_⟩
    intro u v
    simp only [← ha, ← hb]
    exact charpoly_point φ u v
  · exact fun h => ordered_lift h.1 h.2

end IsoComm.Density
