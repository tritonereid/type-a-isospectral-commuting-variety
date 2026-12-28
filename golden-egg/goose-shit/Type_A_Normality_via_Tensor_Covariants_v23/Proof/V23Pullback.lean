import Proof.V23Coordinate
import Proof.V19CovBase

/-! # The four tautological coordinates and the action on the normalization -/

noncomputable section
namespace IsoComm.V23
open Matrix Points
variable {n : ℕ}
local instance normAlg (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance normMod (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

/-- The pullback along the normalization, in the original polynomial model. -/
def pull (n : ℕ) : glRing n →ₐ[ℂ] Norm n :=
  (IsScalarTower.toAlgHom ℂ (Coord n) (Norm n)).comp (coordinate n).toAlgHom

lemma pull_apply (a : glRing n) :
    pull n a = algebraMap (Coord n) (Norm n) (coordinate n a) := rfl

theorem pull_X (n : ℕ) : (pull n).mapMatrix (matA (glCoordinates n)) = Xnorm n := by
  ext i j : 1
  exact congrArg (algebraMap (Coord n) (Norm n)) (xCoordinate i j)

theorem pull_Y (n : ℕ) : (pull n).mapMatrix (matB (glCoordinates n)) = Ynorm n := by
  ext i j : 1
  exact congrArg (algebraMap (Coord n) (Norm n)) (yCoordinate i j)

theorem pull_a (i : Fin n) :
    pull n (eig1 (glCoordinates n) i) = algebraMap (Coord n) (Norm n) (eigA i) := by
  rw [pull_apply,firstCoordinate]

theorem pull_b (i : Fin n) :
    pull n (eig2 (glCoordinates n) i) = algebraMap (Coord n) (Norm n) (eigB i) := by
  rw [pull_apply,secondCoordinate]

def action (n : ℕ) : Cov.Action n ℂ (glRing n) where
  toFun g := ((coordinate n).trans (coordRho n g)).trans (coordinate n).symm
  map_one' := by
    ext1 a
    simp
  map_mul' g h := by
    ext1 a
    simp [map_mul]

theorem action_apply (g : GL (Fin n) ℂ) (a : glRing n) :
    coordinate n (action n g a) = actCoord g (coordinate n a) :=
  (coordinate n).apply_symm_apply _

theorem action_pull (g : GL (Fin n) ℂ) (a : glRing n) :
    rho n g (pull n a) = pull n (action n g a) := by
  rw [pull_apply,pull_apply,action_apply,rho_base]

def parameterValue (p : Param n) : glRing n →ₐ[ℂ] ℂ :=
  (value p).comp (coordinate n).toAlgHom

theorem action_value (g : GL (Fin n) ℂ) (p : Param n) (a : glRing n) :
    parameterValue p (action n g a) = parameterValue (move g p) a := by
  change value p (coordinate n (action n g a)) = _
  rw [action_apply]
  rfl

/-- The action is inverse pullback for simultaneous conjugation, with
the two ordered lists held fixed. -/
theorem action_coordinates (g : GL (Fin n) ℂ) (p : Param n) :
    let z := fun j => parameterValue p (action n g (glCoordinates n j))
    matA z = (g⁻¹).val * x p * g.val ∧ matB z = (g⁻¹).val * y p * g.val ∧
    eig1 z = p.2.1 ∧ eig2 z = p.2.2 := by
  have h : (fun j => parameterValue p (action n g (glCoordinates n j))) =
      entries (Density.diagPoint (move g p)) :=
    funext fun j => (action_value g p _).trans (coordinate_apply j (move g p))
  rw [h]
  exact ⟨x_move g p,y_move g p,rfl,rfl⟩

/-- Lemma 1.3 with the normalization of the image closure identified
inside its fraction field. -/
theorem lemma13 (n : ℕ) :
    IsFractionRing (glRing n) (Rat n) ∧ IsIntegralClosure (Norm n) (glRing n) (Rat n) ∧
    Submodule.span ℂ (Cov.entries (rho n)) = ⊤ :=
  ⟨fraction_field n, normalization n, V19.lemma13 n⟩

end IsoComm.V23
