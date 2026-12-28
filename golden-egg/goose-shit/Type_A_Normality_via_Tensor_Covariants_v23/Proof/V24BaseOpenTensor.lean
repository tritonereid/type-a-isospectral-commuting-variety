import Proof.V24BaseOpenFactors

/-!
# Keeping the dual Procesi factor in the local calculation

The tensor of the dual Procesi chart module with the product of
ideal factors can be read as the module of operators valued in
that product. Dropping inactive factors then acts by inclusion of
the ideals containing the operator values.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
open V19.Hilb.Glued V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth
open V19.Hilb.Affine.Descent V19.Hilb.Affine Interpolation
open TensorProduct
open scoped TensorProduct
variable {n m : ℕ} {S : Finset (Fin (count n m))} {D E : Finset (Fin n)}

variable (hS : S.Nonempty)

abbrev dropTensor (h : D ⊆ E) : Twisted S E →ₗ[A S] Twisted S D :=
  ((SingleMark.dropFactors hS h).lTensor (Dual S)).lTensor (U S)

lemma drop_apply (h : D ⊆ E) (x : Twisted S E) (z : U S) :
    (External.identify hS D (dropTensor hS h x) z).val =
      (External.identify hS E x z).val := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      Submodule.coe_add,Submodule.coe_add,hx,hy]
  | tmul u t =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      rw [tmul_add,map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
        Submodule.coe_add,Submodule.coe_add,ht,ht']
    | tmul f y =>
      rw [dropTensor,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,identify_tmul,identify_tmul,
        Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        pullTensor_tmul,pullTensor_tmul,SingleMark.dropFactors_value]

lemma identify_mul (D : Finset (Fin n)) (b : U S) (x : Twisted S D) (z : U S) :
    (External.identify hS D (b • x) z).val = b * (External.identify hS D x z).val := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [smul_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      Submodule.coe_add,Submodule.coe_add,hx,hy,mul_add]
  | tmul u t =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      rw [tmul_add,smul_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
        Submodule.coe_add,Submodule.coe_add,ht,ht',mul_add]
    | tmul f y =>
      rw [smul_tmul',identify_tmul,identify_tmul,
        Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
        pullTensor_tmul,pullTensor_tmul,smul_eq_mul,mul_assoc]
      exact smul_comm (f z) b _

theorem drop_inj (h : D ⊆ E) : Function.Injective (dropTensor hS h) := by
  intro x y he
  apply (External.identify hS E).injective
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [← drop_apply hS h x z,← drop_apply hS h y z,he]


end IsoComm.V23.BaseOpen
