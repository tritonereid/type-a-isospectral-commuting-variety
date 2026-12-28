import Proof.V19CxPiMul
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Pullback and descent of the multiplication isomorphism
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct PiTensorProduct
open scoped Classical

variable {A : Type} [CommRing A] {ι : Type}

variable (B : Type) [CommRing B] [Algebra A B] (L M : Ideal A)

def pullMap : B ⊗[A] L →ₗ[B] B :=
  (AlgebraTensorModule.rid A B B).toLinearMap.comp
    (AlgebraTensorModule.lTensor B B L.subtype)

lemma pullMap_tmul (b : B) (x : L) :
    pullMap B L (b ⊗ₜ[A] x) = b * algebraMap A B x.val := by
  change x.val • b = _
  rw [Algebra.smul_def,mul_comm]

theorem pullMap_range :
    LinearMap.range (pullMap B L) = L.map (algebraMap A B) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨u,rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul b x =>
      rw [pullMap_tmul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ x.property)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · intro x hx
    exact ⟨1 ⊗ₜ[A] (⟨x,hx⟩ : L),by rw [pullMap_tmul,one_mul]⟩

section Flat
variable [Module.Flat A B]

lemma pullMap_inj : Function.Injective (pullMap B L) :=
  (AlgebraTensorModule.rid A B B).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap L.subtype L.injective_subtype)

def pull : (B ⊗[A] L) ≃ₗ[B] L.map (algebraMap A B) :=
  (LinearEquiv.ofInjective (pullMap B L) (pullMap_inj B L)).trans
    (LinearEquiv.ofEq _ _ (pullMap_range B L))

lemma pull_tmul (b : B) (x : L) : (pull B L (b ⊗ₜ[A] x)).val = b * algebraMap A B x.val :=
  pullMap_tmul B L b x

def pullBoth : (B ⊗[A] (L ⊗[A] M)) ≃ₗ[B]
    (L.map (algebraMap A B) ⊗[B] M.map (algebraMap A B)) :=
  (AlgebraTensorModule.distribBaseChange A B L M).trans (TensorProduct.congr (pull B L) (pull B M))

lemma pullBoth_one (x : L ⊗[A] M) :
    Submodule.mulMap _ _ (pullBoth B L M (1 ⊗ₜ[A] x)) =
      algebraMap A B (Submodule.mulMap L M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [pullBoth,LinearEquiv.trans_apply,AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.congr_tmul,Submodule.mulMap_tmul,pull_tmul,one_mul,map_mul]
  | add x y hx hy => rw [tmul_add,map_add,map_add,hx,hy,map_add,map_add]

end Flat

theorem descend [Module.FaithfullyFlat A B]
    (h : Function.Injective (Submodule.mulMap (L.map (algebraMap A B)) (M.map (algebraMap A B)))) :
    Function.Injective (Submodule.mulMap L M) := by
  intro x y he
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A:=A) (B:=B) (L ⊗[A] M)
  apply (pullBoth B L M).injective
  apply h
  change Submodule.mulMap _ _ (pullBoth B L M (1 ⊗ₜ[A] x)) =
    Submodule.mulMap _ _ (pullBoth B L M (1 ⊗ₜ[A] y))
  rw [pullBoth_one,pullBoth_one,he]

end IsoComm.V19.Hilb.External

