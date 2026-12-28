import Proof.V23PairExtension

/-! # Equivariant coordinates on a base-changed Procesi algebra -/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
variable {n m : ℕ}

scoped instance labels : MulAction (Orderings m) (CoordIndex n m) where
  smul g := Sum.map id (Sum.map g g)
  one_smul i := by rcases i with v | (j|j) <;> rfl
  mul_smul g h i := by rcases i with v | (j|j) <;> rfl

theorem coordinate (σ : Orderings m) (i : CoordIndex n m) :
    qPoly σ (MvPolynomial.X i) = (MvPolynomial.X (σ • i) : R n m) := by
  rcases i with (j|j)|(j|j)
  · exact q_zx σ j
  · exact q_zy σ j
  · exact q_px σ j
  · exact q_py σ j

variable (S : Finset (Fin (count n m)))

def action : Orderings m →* (U S ≃ₐ[A S] U S) where
  toFun g :=
    { __ := act g S
      map_smul' a x := by
        change act g S (a • x) = a • act g S x
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        exact congrArg (· * act g S x) (constant g a)
      invFun := act g⁻¹ S
      left_inv := fun x => Subtype.ext (by
        change perm n g⁻¹ (perm n g x.val) = _
        rw [← perm_mul,inv_mul_cancel,perm_one])
      right_inv := fun x => Subtype.ext (by
        change perm n g (perm n g⁻¹ x.val) = _
        rw [← perm_mul,mul_inv_cancel,perm_one]) }
  map_one' := AlgEquiv.ext fun x => Subtype.ext (perm_one x.val)
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext (perm_mul g h x.val)

variable (D : Type) [CommRing D] [Algebra (A S) D]

def extAction : Orderings m →* (ExtAlg D S ≃ₐ[D] ExtAlg D S) where
  toFun g := Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) (action S g)
  map_one' := by rw [map_one]; exact Algebra.TensorProduct.congr_refl
  map_mul' g h := by
    rw [map_mul]
    exact Algebra.TensorProduct.congr_trans (AlgEquiv.refl : D ≃ₐ[D] D) (AlgEquiv.refl : D ≃ₐ[D] D)
      (action S h) (action S g)

theorem extAction_tmul (g : Orderings m) (d : D) (u : U S) :
    extAction S D g (d ⊗ₜ[A S] u) = d ⊗ₜ[A S] act g S u := rfl

variable [Algebra ℂ D] [IsScalarTower ℂ (A S) D]

theorem equivariant (g : Orderings m) (i : CoordIndex n m) :
    extAction S D g (polynomial D S (MvPolynomial.X i)) =
      polynomial D S (MvPolynomial.X (g • i)) := by
  change extAction S D g ((1:D) ⊗ₜ[A S] coords S (MvPolynomial.X i)) =
    (1:D) ⊗ₜ[A S] coords S (MvPolynomial.X (g • i))
  rw [extAction_tmul,label,coordinate]

end IsoComm.V23.Pair
