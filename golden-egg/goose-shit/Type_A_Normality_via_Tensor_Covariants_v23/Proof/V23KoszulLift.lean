import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Flat.Stability

/-! # Extension from a tensor factor in a scalar tower -/

noncomputable section
namespace IsoComm.V23.Koszul

open scoped TensorProduct
variable {R D S V C : Type} [CommRing R] [CommRing D] [CommRing S]
  [Algebra R D] [Algebra D S] [Algebra R S] [IsScalarTower R D S]
  [CommRing V] [Algebra R V] [CommRing C] [Algebra R C] [Algebra D C]
  [IsScalarTower R D C] [Algebra S C] [IsScalarTower D S C] [IsScalarTower R S C]
  (a : V →ₐ[R] C)

/-- Extend a map on the original factor to a map out of the scalar extension. -/
def liftTensor (D : Type) [CommRing D] [Algebra R D] [Algebra D C] [IsScalarTower R D C] :
    D ⊗[R] V →ₐ[D] C :=
  Algebra.TensorProduct.lift (Algebra.ofId D C) a fun _ _ => .all _ _

lemma liftTensor_tmul (d : D) (v : V) :
    liftTensor a D (d ⊗ₜ[R] v) = algebraMap D C d * a v :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

lemma liftTensor_one (D : Type) [CommRing D] [Algebra R D] [Algebra D C]
    [IsScalarTower R D C] (v : V) : liftTensor a D ((1 : D) ⊗ₜ[R] v) = a v := by
  rw [liftTensor_tmul,map_one,one_mul]

lemma liftTensor_base (ha : IsBaseChange S a.toLinearMap) :
    IsBaseChange S (liftTensor a D).toLinearMap := by
  apply IsBaseChange.of_comp (TensorProduct.isBaseChange R V D)
  have h : ((liftTensor a D).toLinearMap.restrictScalars R).comp (TensorProduct.mk R D V 1) =
      a.toLinearMap := LinearMap.ext (liftTensor_one a D)
  rwa [h]

omit [Algebra R S] [IsScalarTower R D S] [IsScalarTower R S C] in
lemma liftTensor_equivariant (σ : V ≃ₐ[R] V) (τ : C ≃ₐ[S] C)
    (h : ∀ v, a (σ v) = τ (a v)) (m : D ⊗[R] V) :
    liftTensor a D (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) σ m) =
      τ (liftTensor a D m) := by
  induction m using TensorProduct.inductionOn with
  | tmul d v =>
    change liftTensor a D (d ⊗ₜ[R] σ v) = _
    rw [liftTensor_tmul,liftTensor_tmul,h,map_mul τ,
      IsScalarTower.algebraMap_apply D S C,AlgEquiv.commutes]
  | add x y hx hy => simp only [map_add,hx,hy]


end IsoComm.V23.Koszul
