import Proof.V19CovMain
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The tensor source in (1) and its word basis -/

noncomputable section
namespace IsoComm.V23.Tensors
open Cov Matrix TensorProduct Module
open scoped TensorProduct
variable {n m : ℕ}

abbrev Standard (n : ℕ) := Fin n → ℂ
abbrev Source (n m : ℕ) := ⨂[ℂ] (_ : Fin m), Standard n
abbrev Sym (n m : ℕ) := SymmetricPower ℂ (Fin m) (Standard n)
abbrev Target (n m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :=
  A ⊗[ℂ] Source n m

def words (n m : ℕ) : Basis (Word n m) ℂ (Source n m) :=
  Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin n)

theorem words_apply (s : Word n m) :
    words n m s = ⨂ₜ[ℂ] j, Pi.single (s j) (1 : ℂ) := by
  simp [words]

lemma word_tprod (x : Fin m → Standard n) (r : Word n m) :
    (words n m).repr (⨂ₜ[ℂ] j, x j) r = ∏ j, x j (r j) := by
  simp [words]

variable {A : Type} [CommRing A] [Algebra ℂ A]

def components (n m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    Target n m A ≃ₗ[ℂ] (Word n m → A) :=
  ((words n m).baseChange A).equivFun.restrictScalars ℂ

@[simp] lemma components_tmul (a : A) (x : Source n m) (r : Word n m) :
    components n m A (a ⊗ₜ[ℂ] x) r = (words n m).repr x r • a :=
  Basis.baseChange_repr_tmul A (words n m) a x r

def encode (f : Source n m →ₗ[ℂ] Target n m A) : Tensor n m A :=
  Matrix.of fun r s => components n m A (f (words n m s)) r

def decode (T : Tensor n m A) : Source n m →ₗ[ℂ] Target n m A :=
  (words n m).constr ℂ fun s => (components n m A).symm (fun r => T r s)

lemma encode_apply (f : Source n m →ₗ[ℂ] Target n m A) (r s : Word n m) :
    encode f r s = components n m A (f (words n m s)) r := rfl

lemma decode_words (T : Tensor n m A) (s : Word n m) :
    decode T (words n m s) = (components n m A).symm (fun r => T r s) :=
  Basis.constr_basis _ _ _ _

@[simp] lemma encode_decode (T : Tensor n m A) : encode (decode T) = T := by
  refine Matrix.ext fun r s => ?_
  rw [encode_apply,decode_words,LinearEquiv.apply_symm_apply]

@[simp] lemma decode_encode (f : Source n m →ₗ[ℂ] Target n m A) : decode (encode f) = f := by
  apply (words n m).ext
  intro s
  rw [decode_words]
  exact (components n m A).symm_apply_apply _

def matrices (n m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    (Source n m →ₗ[ℂ] Target n m A) ≃ₗ[ℂ] Tensor n m A where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  map_add' f g := Matrix.ext fun r s => by
    simp [encode_apply]
  map_smul' c f := Matrix.ext fun r s => by
    simp [encode_apply]

end IsoComm.V23.Tensors
