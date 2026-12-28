import Proof.Descent
import Proof.Trace

/-! A concrete normality criterion for the reduced simultaneous-conjugation image.
All the vector spaces in the criterion refer to the actual coordinate ring. -/

open Matrix
noncomputable section
namespace IsoComm
variable {n : ℕ}

def coordRho (n : ℕ) : Cov.Action n ℂ (Coord n) where
  toFun := actCoord
  map_one' := by
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    funext p
    change a.val (move 1 p) = a.val p
    simp [move]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    funext p
    change a.val (move (g*h) p) = _
    rw [move_mul]
    rfl

lemma coord_equivariant (P : Matrix (Fin n) (Fin n) (Coord n))
    (hp : ∀ (g : GL (Fin n) ℂ) (p : Param n), (value (move g p)).mapMatrix P =
      (g⁻¹).val * (value p).mapMatrix P * g.val) :
    Cov.Equivariant (coordRho n) P := by
  intro g
  refine Matrix.ext fun i j => ?_
  apply Subtype.ext
  funext p
  let e := value p
  let G := (algebraMap ℂ (Coord n)).mapMatrix g.val
  have hg : e.mapMatrix G = g.val := by
    refine Matrix.ext fun a b => ?_
    exact e.commutes (g.val a b)
  have ht : e.mapMatrix ((coordRho n g).mapMatrix P) = (value (move g p)).mapMatrix P := rfl
  change e.mapMatrix (G * (coordRho n g).mapMatrix P) i j = e.mapMatrix (P * G) i j
  rw [map_mul, map_mul, hg, ht, hp, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

lemma lift_equivariant {P : Matrix (Fin n) (Fin n) (Coord n)}
    (hp : Cov.Equivariant (coordRho n) P) :
    Cov.Equivariant (rho n) ((algebraMap (Coord n) (Norm n)).mapMatrix P) := by
  intro g
  let f := algebraMap (Coord n) (Norm n)
  have hg : f.mapMatrix ((algebraMap ℂ (Coord n)).mapMatrix g.val) =
      (algebraMap ℂ (Norm n)).mapMatrix g.val := by
    refine Matrix.ext fun i j => ?_
    exact (IsScalarTower.algebraMap_apply ℂ (Coord n) (Norm n) (g.val i j)).symm
  have he : f.mapMatrix ((coordRho n g).mapMatrix P) =
      (rho n g).mapMatrix (f.mapMatrix P) := by
    refine Matrix.ext fun i j => ?_
    exact (rho_base g (P i j)).symm
  have h := congrArg f.mapMatrix (hp g)
  rw [map_mul, map_mul, hg, he] at h
  exact h

abbrev Xnorm (n : ℕ) := (algebraMap (Coord n) (Norm n)).mapMatrix (Xmat n)
abbrev Ynorm (n : ℕ) := (algebraMap (Coord n) (Norm n)).mapMatrix (Ymat n)

theorem X_equivariant (n : ℕ) : Cov.Equivariant (rho n) (Xnorm n) :=
  lift_equivariant (coord_equivariant (Xmat n) (fun g p => x_move g p))

theorem Y_equivariant (n : ℕ) : Cov.Equivariant (rho n) (Ynorm n) :=
  lift_equivariant (coord_equivariant (Ymat n) (fun g p => y_move g p))

/-- The degree m+1 cokernel in §2. -/
abbrev Top (n m : ℕ) := Cov.TopCohomology (X_equivariant n) (Y_equivariant n) m

theorem normal_of_top (hs : Cov.EntrySpanning (rho n))
    (hv : ∀ m, Subsingleton (Top n m)) : IsIntegrallyClosed (Coord n) :=
  Cov.normal_of_vanishing (X_equivariant n) (Y_equivariant n) (Rat n)
    ⟨Xmat n,rfl⟩ ⟨Ymat n,rfl⟩ hs (invariant_descent n) hv

end IsoComm
