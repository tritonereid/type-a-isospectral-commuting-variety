import Proof.V23Words

/-!
# Equivariant linear maps on a tensor power

We compare genuine linear maps of complex vector spaces to the matrix
presentation by acting on every input word. The coefficient algebra and
the standard representation each carry their own action.
-/

noncomputable section
namespace IsoComm.V23.Tensors
open Cov Matrix TensorProduct Module
open scoped TensorProduct
variable {n m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

def input (m : ℕ) (g : GL (Fin n) ℂ) : Module.End ℂ (Source n m) :=
  PiTensorProduct.map fun _ => g.val.mulVecLin

def output (ρ : Cov.Action n ℂ A) (m : ℕ) (g : GL (Fin n) ℂ) :
    Module.End ℂ (Target n m A) :=
  TensorProduct.map (ρ g).toLinearMap (input m g)

def maps (ρ : Cov.Action n ℂ A) (m : ℕ) :
    Submodule ℂ (Source n m →ₗ[ℂ] Target n m A) where
  carrier := {f | ∀ (g : GL (Fin n) ℂ) (x : Source n m),
    output ρ m g (f x) = f (input m g x)}
  zero_mem' := fun g x => map_zero (output ρ m g)
  add_mem' := by
    intro f h hf hh g x
    rw [LinearMap.add_apply,map_add,hf g,hh g,LinearMap.add_apply]
  smul_mem' := by
    intro c f hf g x
    rw [LinearMap.smul_apply,map_smul,hf g,LinearMap.smul_apply]

lemma input_word (g : GL (Fin n) ℂ) (r s : Word n m) :
    (words n m).repr (input m g (words n m s)) r = ∏ j, g.val (r j) (s j) := by
  rw [words_apply,input,PiTensorProduct.map_tprod,word_tprod]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply]

lemma word_power (g : GL (Fin n) ℂ) (r s : Word n m) :
    algebraMap ℂ A ((words n m).repr (input m g (words n m s)) r) =
      power ((algebraMap ℂ A).mapMatrix g.val) m r s := by
  rw [input_word,map_prod]
  rfl

lemma encode_input (f : Source n m →ₗ[ℂ] Target n m A) (g : GL (Fin n) ℂ)
    (r s : Word n m) :
    components n m A (f (input m g (words n m s))) r =
      (encode f * power ((algebraMap ℂ A).mapMatrix g.val) m) r s := by
  rw [← (words n m).sum_repr (input m g (words n m s))]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def,word_power,mul_comm]
  rfl

lemma target_expand (y : Target n m A) :
    ∑ j : Word n m, components n m A y j ⊗ₜ[ℂ] words n m j = y := by
  have h := ((words n m).baseChange A).sum_repr y
  simp only [Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
  exact h

lemma encode_output (ρ : Cov.Action n ℂ A) (f : Source n m →ₗ[ℂ] Target n m A)
    (g : GL (Fin n) ℂ) (r s : Word n m) :
    components n m A (output ρ m g (f (words n m s))) r =
      (power ((algebraMap ℂ A).mapMatrix g.val) m * (ρ g).mapMatrix (encode f)) r s := by
  rw [← target_expand (f (words n m s))]
  simp only [output,map_sum,TensorProduct.map_tmul,Finset.sum_apply,components_tmul,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def,word_power]
  rfl

theorem mem_space_iff (ρ : Cov.Action n ℂ A) (f : Source n m →ₗ[ℂ] Target n m A) :
    encode f ∈ Cov.space ρ m ↔ f ∈ maps ρ m := by
  constructor
  · intro h g x
    have he : (output ρ m g).comp f = f.comp (input m g) := by
      apply (words n m).ext
      intro s
      apply (components n m A).injective
      funext r
      rw [LinearMap.comp_apply,LinearMap.comp_apply,encode_output,encode_input,h g]
    exact DFunLike.congr_fun he x
  · intro h g
    refine Matrix.ext fun r s => ?_
    rw [← encode_output,← encode_input,h g]

/-- Definition 1.2 as the subspace of explicit intertwining linear maps. -/
def matrixModel (ρ : Cov.Action n ℂ A) (m : ℕ) :
    maps ρ m ≃ₗ[ℂ] Cov.space ρ m where
  toFun f := ⟨encode f.val,(mem_space_iff ρ _).mpr f.property⟩
  invFun T := ⟨decode T.val,(mem_space_iff ρ _).mp (by rw [encode_decode]; exact T.property)⟩
  left_inv f := Subtype.ext (decode_encode f.val)
  right_inv T := Subtype.ext (encode_decode T.val)
  map_add' f h := Subtype.ext (map_add (matrices n m A) f.val h.val)
  map_smul' c f := Subtype.ext ((matrices n m A).map_smul c f.val)

end IsoComm.V23.Tensors
