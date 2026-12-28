import Proof.V23PairExact
import Proof.V23KoszulAlgebraChange
import Proof.V23KoszulPushout
import Proof.V23KoszulLift

/-! # The two coefficient algebras on a closed fiber of a chart product -/

noncomputable section
namespace IsoComm.V23.Pair.Point
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Koszul
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {n m : ℕ} (S : Finset (Fin (count n m))) {T : Finset (Fin (count n m))}
  (x : A T →ₐ[ℂ] ℂ)

/-- The Procesi algebra at a rational point of the second chart. -/
abbrev Fiber :=
  letI := x.toRingHom.toAlgebra
  ExtAlg ℂ T

def fiberAction : Orderings m →* (Fiber x ≃ₐ[ℂ] Fiber x) :=
  letI := x.toRingHom.toAlgebra
  extAction T ℂ

def fiberPolynomial : R n m →ₐ[ℂ] Fiber x :=
  letI := x.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (A T) ℂ := .of_algebraMap_eq fun a => (x.commutes a).symm
  Pair.polynomial ℂ T

abbrev Second := A S ⊗[ℂ] Fiber x

def tau : Orderings m →* (Second S x ≃ₐ[A S] Second S x) where
  toFun g := Algebra.TensorProduct.congr (AlgEquiv.refl : A S ≃ₐ[A S] A S) (fiberAction x g)
  map_one' := by rw [map_one]; exact Algebra.TensorProduct.congr_refl
  map_mul' g h := by
    rw [map_mul]
    exact Algebra.TensorProduct.congr_trans (AlgEquiv.refl : A S ≃ₐ[A S] A S)
      (AlgEquiv.refl : A S ≃ₐ[A S] A S) (fiberAction x h) (fiberAction x g)

def polynomial : R n m →ₐ[ℂ] Second S x :=
  Algebra.TensorProduct.includeRight.comp (fiberPolynomial x)

lemma left_equivariant (g : Orderings m) (i : CoordIndex n m) :
    action S g (coords S (MvPolynomial.X i)) = coords S (MvPolynomial.X (g • i)) :=
  (label (S := S) g _).trans (congrArg (coords S) (coordinate g i))

lemma right_equivariant (g : Orderings m) (i : CoordIndex n m) :
    tau S x g (polynomial S x (MvPolynomial.X i)) =
      polynomial S x (MvPolynomial.X (g • i)) := by
  let := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ (A T) ℂ := .of_algebraMap_eq fun a => (x.commutes a).symm
  exact congrArg (fun v : Fiber x => (1 : A S) ⊗ₜ[ℂ] v) (equivariant T ℂ g i)

abbrev differential :=
  equivDiff (D := A S) (G := Orderings m) (ι := CoordIndex n m) (k := ℂ)
    (P := U S) (Q := Second S x) (coords S) (polynomial S x) (action S) (tau S x)
    (left_equivariant S) (right_equivariant S x)

abbrev homology :=
  invariantH (A S) (G := Orderings m) (ι := CoordIndex n m) (k := ℂ)
    (P := U S) (Q := Second S x) (coords S) (polynomial S x) (action S) (tau S x)
    (left_equivariant S) (right_equivariant S x)

abbrev pairH (S T : Finset (Fin (count n m))) :=
  invariantH (Product S T) (G := Orderings m) (ι := CoordIndex n m) (k := ℂ)
    (P := Pair.P S T) (Q := Pair.Q S T)
    (Pair.X S T) (Pair.Y S T) (Pair.rho S T) (Pair.tau S T)
    (equivariant S (Product S T)) (equivariant T (Product S T))

theorem parameter_flat (T : Finset (Fin (count n m))) : Module.Flat (A T) (Product S T) := by
  let e := Algebra.IsPushout.equiv ℂ (A T) (A S) (Product S T)
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

lemma second_finite (hT : T.Nonempty) : Module.Finite (A S) (Second S x) := by
  let := x.toRingHom.toAlgebra
  have : Module.Finite ℂ (Fiber x) := ext_finite ℂ T hT
  exact Module.Finite.base_change ℂ (A S) (Fiber x)

lemma second_projective : Module.Projective (A S) (Second S x) := by
  infer_instance

end IsoComm.V23.Pair.Point
