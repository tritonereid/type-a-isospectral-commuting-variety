import Proof.V23Representation

/-! # Passing from the tensor power to the symmetric power -/

noncomputable section
namespace IsoComm.V23.Tensors
open Cov Matrix TensorProduct Module
open scoped TensorProduct
variable {n m : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

abbrev projection (n m : ℕ) : Source n m →ₗ[ℂ] Sym n m :=
  SymmetricPower.mk ℂ (Fin m) (Standard n)

lemma onto (n m : ℕ) : Function.Surjective (projection n m) :=
  LinearMap.range_eq_top.mp (SymmetricPower.range_mk _ _ _)

def Symmetric (f : Source n m →ₗ[ℂ] W) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → Standard n),
    f (⨂ₜ[ℂ] j, x (σ j)) = f (⨂ₜ[ℂ] j, x j)

lemma symmetric_projection (f : Sym n m →ₗ[ℂ] W) :
    Symmetric (f.comp (projection n m)) :=
  fun σ x => congrArg f (SymmetricPower.tprod_equiv σ x)

def descendAdd (f : Source n m →ₗ[ℂ] W) (h : Symmetric f) : Sym n m →+ W :=
  AddCon.lift _ f.toAddMonoidHom <| AddCon.addConGen_le.mpr (by
    intro x y hxy
    cases hxy with
    | perm e v => exact (h e v).symm)

def descend (f : Source n m →ₗ[ℂ] W) (h : Symmetric f) : Sym n m →ₗ[ℂ] W where
  __ := descendAdd f h
  map_smul' c x := by
    obtain ⟨y,rfl⟩ := onto n m x
    exact map_smul f c y

@[simp] lemma descend_apply (f : Source n m →ₗ[ℂ] W) (h : Symmetric f) (x : Source n m) :
    descend f h (projection n m x) = f x := rfl

theorem symmetric_words (f : Source n m →ₗ[ℂ] W) :
    Symmetric f ↔ ∀ (σ : Equiv.Perm (Fin m)) (s : Word n m),
      f (words n m (s ∘ σ)) = f (words n m s) := by
  constructor
  · intro h σ s
    rw [words_apply,words_apply]
    exact h σ fun j => Pi.single (s j) 1
  · intro h σ x
    let t := PiTensorProduct.reindex ℂ (fun _ : Fin m => Standard n) σ.symm
    have he : f.comp t.toLinearMap = f := by
      apply (words n m).ext
      intro s
      rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
      have hw : t (words n m s) = words n m (s ∘ σ) := by
        rw [words_apply,words_apply,PiTensorProduct.reindex_tprod]
        rfl
      rw [hw,h]
    have hx := DFunLike.congr_fun he (⨂ₜ[ℂ] j, x j)
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,PiTensorProduct.reindex_tprod] at hx
    exact hx

lemma projection_input (m : ℕ) (g : GL (Fin n) ℂ) :
    Symmetric ((projection n m).comp (input m g)) := by
  intro σ x
  simp only [LinearMap.comp_apply,input,PiTensorProduct.map_tprod]
  exact SymmetricPower.tprod_equiv σ (fun j => g.val.mulVecLin (x j))

def symInput (m : ℕ) (g : GL (Fin n) ℂ) : Module.End ℂ (Sym n m) :=
  descend _ (projection_input m g)

lemma symInput_projection (g : GL (Fin n) ℂ) (x : Source n m) :
    symInput m g (projection n m x) = projection n m (input m g x) := rfl

variable {A : Type} [CommRing A] [Algebra ℂ A]

def symMaps (ρ : Cov.Action n ℂ A) (m : ℕ) :
    Submodule ℂ (Sym n m →ₗ[ℂ] Target n m A) where
  carrier := {f | ∀ (g : GL (Fin n) ℂ) (x : Sym n m),
    output ρ m g (f x) = f (symInput m g x)}
  zero_mem' := fun g x => map_zero (output ρ m g)
  add_mem' := by
    intro f h hf hh g x
    rw [LinearMap.add_apply,map_add,hf g,hh g,LinearMap.add_apply]
  smul_mem' := by
    intro c f hf g x
    rw [LinearMap.smul_apply,map_smul,hf g,LinearMap.smul_apply]

theorem mem_symMaps (ρ : Cov.Action n ℂ A) (f : Sym n m →ₗ[ℂ] Target n m A) :
    f ∈ symMaps ρ m ↔ f.comp (projection n m) ∈ maps ρ m :=
  ⟨fun hf g x => hf g (projection n m x), fun h g y => by
    obtain ⟨x,rfl⟩ := onto n m y
    exact h g x⟩

end IsoComm.V23.Tensors
