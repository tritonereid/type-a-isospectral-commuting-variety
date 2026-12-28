import Proof.V24SingleMarkProduct

/-! # Multiplication into the unmarked structure sheaf -/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

abbrev unmarked (n m : ℕ) := orderedFamily n (∅ : Finset (Fin m))

def multiply (hS : S.Nonempty) (D : Finset (Fin m)) :
    BaseTensor S D →ₗ[A S] BaseFamily S ∅ :=
  (baseSum S ∅).mkQ.comp ((baseProduct S D).subtype.comp (baseTensor hS D).toLinearMap)

lemma multiply_apply (hS : S.Nonempty) (x : BaseTensor S D) :
    multiply hS D x = Ideal.Quotient.mk (baseSum S ∅) (baseTensor hS D x).val := rfl

def multDiagram (n : ℕ) (D : Finset (Fin m)) :
    Cartesian.Morphism (idealDiagram n D) (diagram n ∅) where
  app i := multiply i.property D
  natural := by
    intro i j u x
    change multiply j.property D (baseTensorRes u D x) =
      Q.jump (inclBase u) (baseSum_map i.property u ∅) (multiply i.property D x)
    rw [multiply_apply,multiply_apply,baseTensor_natural i.property,Q.jump_mk]

abbrev multMap (n : ℕ) (D : Finset (Fin m)) : productSheaf n D ⟶ unmarked n m :=
  onOrdered (multDiagram n D)

lemma baseChange_mul {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    {I : Ideal B} {J : Ideal C} (h : I.map (algebraMap B C) = J)
    (u : C) (x : B) :
    Q.baseChange h (Ideal.Quotient.mk J (u * algebraMap B C x)) =
      u ⊗ₜ[B] (Ideal.Quotient.mk I x) := by
  rw [Q.baseChange_mk,mul_comm,← Algebra.smul_def,smul_tmul,Algebra.smul_def,mul_one]
  rfl

def chartMultiply (hS : S.Nonempty) (D : Finset (Fin m)) :
    Plain S D →ₗ[U S] (U S ⊗[A S] BaseFamily S ∅) :=
  (Q.baseChange (ordered_sum hS ∅)).toLinearMap.comp
    ((incidence S ∅).mkQ.comp ((idealProduct S D).subtype.comp (pullTensor hS D).toLinearMap))

lemma pull_multiply (hS : S.Nonempty) (x : Plain S D) :
    (multiply hS D).lTensor (U S) x =
      Q.baseChange (ordered_sum hS ∅)
        (Ideal.Quotient.mk (incidence S ∅) (pullTensor hS D x).val) := by
  change _ = chartMultiply hS D x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul u y =>
    change _ = Q.baseChange (ordered_sum hS ∅)
      (Ideal.Quotient.mk (incidence S ∅) (pullTensor hS D (u ⊗ₜ[A S] y)).val)
    rw [LinearMap.lTensor_tmul,pullTensor_tmul,multiply_apply]
    exact (baseChange_mul (ordered_sum hS ∅) u (baseTensor hS D y).val).symm

theorem productRead_mul (hS : S.Nonempty) (x : idealProduct S D) :
    (multMap n D).app (orderedMap S hS ''ᵁ ⊤) (productRead hS D x) =
      orderedRead hS ∅ (Ideal.Quotient.mk (incidence S ∅) x.val) := by
  refine (readOrdered_map (multDiagram n D) hS ((pullTensor hS D).symm x)).trans ?_
  apply congrArg (readOrdered (diagram n ∅) hS)
  exact (pull_multiply hS ((pullTensor hS D).symm x)).trans
    (by rw [LinearEquiv.apply_symm_apply]; rfl)


end IsoComm.V23.SingleMark
