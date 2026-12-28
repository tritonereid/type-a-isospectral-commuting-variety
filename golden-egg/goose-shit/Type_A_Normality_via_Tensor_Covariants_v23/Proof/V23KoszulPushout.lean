import Mathlib.RingTheory.IsTensorProduct

/-! # Base change of a product of two affine schemes at a rational point -/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
  (A : Type) [CommRing A] [Algebra k A] (x : B →ₐ[k] k)

def evaluate : A ⊗[k] B →ₐ[A] A :=
  Algebra.TensorProduct.lift (AlgHom.id A A) ((Algebra.ofId k A).comp x) fun _ _ => .all _ _

lemma evaluate_tmul (a : A) (b : B) :
    evaluate A x (a ⊗ₜ[k] b) = a * algebraMap k A (x b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

lemma evaluate_left (a : A) : evaluate A x (algebraMap A (A ⊗[k] B) a) = a :=
  (evaluate A x).commutes a

lemma evaluate_right (b : B) :
    evaluate A x (algebraMap B (A ⊗[k] B) b) = algebraMap k A (x b) := by
  change evaluate A x ((1 : A) ⊗ₜ[k] b) = _
  rw [evaluate_tmul,one_mul]

lemma evaluate_base :
    letI : SMul B (A ⊗[k] B) := (inferInstance : Algebra B (A ⊗[k] B)).toSMul
    letI : Module B (A ⊗[k] B) := (inferInstance : Module B (A ⊗[k] B))
    letI := x.toRingHom.toAlgebra
    letI := ((algebraMap k A).comp x.toRingHom).toAlgebra
    letI := (evaluate A x).toRingHom.toAlgebra
    letI : IsScalarTower B (A ⊗[k] B) A :=
      .of_algebraMap_eq fun b => (evaluate_right A x b).symm
    letI : IsScalarTower B k A := .of_algebraMap_eq fun _ => rfl
    IsBaseChange (A ⊗[k] B) (IsScalarTower.toAlgHom B k A).toLinearMap := by
  let : SMul B (A ⊗[k] B) := (inferInstance : Algebra B (A ⊗[k] B)).toSMul
  let : Module B (A ⊗[k] B) := (inferInstance : Module B (A ⊗[k] B))
  let := x.toRingHom.toAlgebra
  let := ((algebraMap k A).comp x.toRingHom).toAlgebra
  let := (evaluate A x).toRingHom.toAlgebra
  let : IsScalarTower B (A ⊗[k] B) A :=
    .of_algebraMap_eq fun b => (evaluate_right A x b).symm
  let : IsScalarTower B k A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k B k := .of_algebraMap_eq fun t => (x.commutes t).symm
  have : IsScalarTower A (A ⊗[k] B) A :=
    .of_algebraMap_eq fun a => (evaluate_left A x a).symm
  have : IsScalarTower k (A ⊗[k] B) A := .of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply k A (A ⊗[k] B)]
    exact (evaluate_left A x _).symm
  have h : Algebra.IsPushout B k (A ⊗[k] B) A :=
    (Algebra.IsPushout.comp_iff k B A (A ⊗[k] B)).mp inferInstance
  exact h.symm.out

end IsoComm.V23.Koszul
