import Proof.V19CxPiMul

/-!
# Naturality of exterior multiplication under a change of rings
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct PiTensorProduct
open scoped Classical

variable {A : Type} [CommRing A] {ι : Type}

variable {B : Type} [CommRing B] {I : ι → Ideal A} {H : ι → Ideal B}

def restrict (φ : A →+* B) (K : Ideal A) (L : Ideal B)
    (h : ∀ x ∈ K, φ x ∈ L) : K →ₛₗ[φ] L where
  toFun x := ⟨φ x.val,h x.val x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_mul _ _ _)

def restrictTensor (φ : A →+* B) (h : ∀ i, ∀ x ∈ I i, φ x ∈ H i) (J : Finset ι) :
    (⨂[A] j : ↥J, ↥(I j.val)) →ₛₗ[φ] (⨂[B] j : ↥J, ↥(H j.val)) :=
  PiTensorProduct.map fun j => restrict φ (I j.val) (H j.val) (h j.val)

theorem tensor_natural (hI : Independent I) (hH : Independent H)
    (φ : A →+* B) (h : ∀ i, ∀ x ∈ I i, φ x ∈ H i) (J : Finset ι)
    (u : ⨂[A] j : ↥J, ↥(I j.val)) :
    (tensorFamily hH J (restrictTensor φ h J u)).val = φ (tensorFamily hI J u).val := by
  induction u using PiTensorProduct.induction_on with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Submodule.coe_add,Submodule.coe_add,map_add,hx,hy]
  | smul_tprod r x =>
    rw [map_smulₛₗ,map_smul,map_smul,SetLike.val_smul,SetLike.val_smul,
      smul_eq_mul,smul_eq_mul,map_mul,tensorFamily_tprod,map_prod]
    rw [restrictTensor,PiTensorProduct.map_tprod,tensorFamily_tprod]
    rfl

theorem natural_image (hI : Independent I) (hH : Independent H)
    (φ : A →+* B) (h : ∀ i, ∀ x ∈ I i, φ x ∈ H i) (J : Finset ι)
    {u : A} (hu : u ∈ ∏ j ∈ J, I j) : φ u ∈ ∏ j ∈ J, H j := by
  obtain ⟨x,hx⟩ := (tensorFamily hI J).surjective ⟨u,hu⟩
  have he := tensor_natural hI hH φ h J x
  rw [hx] at he
  exact he ▸ (tensorFamily hH J (restrictTensor φ h J x)).property

end IsoComm.V19.Hilb.External

