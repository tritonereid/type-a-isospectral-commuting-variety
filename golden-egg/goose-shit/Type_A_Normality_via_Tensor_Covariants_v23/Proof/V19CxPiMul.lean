import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.Ideal.Operations

/-!
# A canonical multiplication isomorphism for independent ideal factors
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct PiTensorProduct
open scoped Classical

variable {A : Type} [CommRing A] {ι : Type}

def Independent (I : ι → Ideal A) : Prop :=
  ∀ (i : ι) (J : Finset ι), i ∉ J → Function.Injective
    (Submodule.mulMap (I i) (∏ j ∈ J, I j))

def multiply (L M : Ideal A) (h : Function.Injective (Submodule.mulMap L M)) :
    (L ⊗[A] M) ≃ₗ[A] ↥(L*M) :=
  LinearEquiv.ofBijective (Submodule.mulMap' L M)
    ⟨fun _ _ he => h (congrArg Subtype.val he),Submodule.mulMap'_surjective _ _⟩

lemma multiply_tmul (L M : Ideal A) (h : Function.Injective (Submodule.mulMap L M))
    (x : L) (y : M) : (multiply L M h (x ⊗ₜ[A] y)).val = x.val*y.val := rfl

lemma split_prod {B τ : Type} [CommMonoid B] [Fintype τ] (t : τ) (f : τ → B) :
    ∏ j, f j = f t * ∏ j : ({t}ᶜ : Set τ), f j := by
  rw [Fintype.prod_eq_mul_prod_compl t f]
  rw [Finset.prod_subtype _ (show ∀ j : τ, j ∈ ({t}ᶜ : Finset τ) ↔
    j ∈ ({t}ᶜ : Set τ) from by simp) f]

variable {I : ι → Ideal A}

lemma split_inj (h : Independent I) {τ : Type} [Fintype τ] (t : τ)
    (f : τ → ι) (hf : Function.Injective f) :
    Function.Injective (Submodule.mulMap (I (f t)) (∏ j : ({t}ᶜ : Set τ), I (f j))) := by
  let g (j : ({t}ᶜ : Set τ)) := f j.val
  have hi : Function.Injective g := hf.comp Subtype.val_injective
  have hne : f t ∉ Finset.univ.image g := by
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact j.property (hf hj)
  have ht := h (f t) _ hne
  rw [Finset.prod_image hi.injOn] at ht
  exact ht


lemma tensor_exists (h : Independent I) (d : ℕ)
    (τ : Type) [Fintype τ] (hd : Fintype.card τ = d) (f : τ → ι)
    (hf : Function.Injective f) :
    ∃ e : (⨂[A] j : τ, ↥(I (f j))) ≃ₗ[A] ↥(∏ j, I (f j)),
      ∀ x : (j : τ) → I (f j), (e (⨂ₜ[A] j, x j)).val = ∏ j, (x j).val := by
  induction d using Nat.strong_induction_on generalizing τ with
  | ind d ih =>
    rcases isEmpty_or_nonempty τ with ht|ht
    · have he : (⊤ : Ideal A) = ∏ j, I (f j) := by simp [Ideal.one_eq_top]
      refine ⟨(PiTensorProduct.isEmptyEquiv τ).trans
        (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ he)),fun x => ?_⟩
      simp only [LinearEquiv.trans_apply,isEmptyEquiv_apply_tprod,Fintype.prod_empty]
      rfl
    let t := Classical.choice ht
    let J := ({t}ᶜ : Set τ)
    let U := fun j : τ => ↥(I (f j))
    let g := fun j : ↥J => f j.val
    have hg : Function.Injective g := hf.comp Subtype.val_injective
    have hj : Fintype.card ↥J < d := by
      rw [← hd]
      exact Fintype.card_subtype_lt (x:=t) (by simp [J])
    obtain ⟨e,he⟩ := ih _ hj ↥J rfl g hg
    let L := ∏ j : ↥J, I (g j)
    have heq : I (f t) * L = ∏ j, I (f j) := (split_prod t (fun j => I (f j))).symm
    let r := equivPiTensorComplSingletonTensor A U t
    let u := LinearEquiv.rTensor (I (f t)) e
    let v := TensorProduct.comm A L (I (f t))
    let w := multiply (I (f t)) L (split_inj h t f hf)
    refine ⟨(((r.trans u).trans v).trans w).trans (LinearEquiv.ofEq _ _ heq),fun x => ?_⟩
    simp only [r,u,v,w,LinearEquiv.trans_apply,equivPiTensorComplSingletonTensor_tprod,
      LinearEquiv.rTensor_tmul,TensorProduct.comm_tmul,LinearEquiv.coe_ofEq_apply,multiply_tmul]
    exact (congrArg ((x t).val * ·) (he fun j : ↥J => x j.val)).trans
      (split_prod t (fun j => (x j).val)).symm

def tensorEquiv {τ : Type} [Fintype τ] (h : Independent I) (f : τ → ι)
    (hf : Function.Injective f) :
    (⨂[A] j : τ, ↥(I (f j))) ≃ₗ[A] ↥(∏ j, I (f j)) :=
  (tensor_exists h _ τ rfl f hf).choose

lemma tensorEquiv_tprod {τ : Type} [Fintype τ] (h : Independent I) (f : τ → ι)
    (hf : Function.Injective f) (x : (j : τ) → I (f j)) :
    (tensorEquiv h f hf (⨂ₜ[A] j, x j)).val = ∏ j, (x j).val :=
  (tensor_exists h _ τ rfl f hf).choose_spec x


def tensorFamily (h : Independent I) (J : Finset ι) :
    (⨂[A] j : ↥J, ↥(I j.val)) ≃ₗ[A] ↥(∏ j ∈ J, I j) :=
  (tensorEquiv h (fun j : ↥J => j.val) Subtype.val_injective).trans
    (LinearEquiv.ofEq _ _ (Finset.prod_subtype J (fun _ => Iff.rfl) I).symm)

lemma tensorFamily_tprod (h : Independent I) (J : Finset ι) (x : (j : ↥J) → I j.val) :
    (tensorFamily h J (⨂ₜ[A] j, x j)).val = ∏ j, (x j).val :=
  tensorEquiv_tprod h _ _ x

end IsoComm.V19.Hilb.External

