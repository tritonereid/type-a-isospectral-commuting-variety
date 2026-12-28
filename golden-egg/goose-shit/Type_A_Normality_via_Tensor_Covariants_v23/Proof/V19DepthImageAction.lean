import Proof.V19DepthImageZero

/-! # Cohomology comparison induced from an explicit kernel isomorphism -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {K L : Complex R}

def atZero (e : (Ker K) ≃ₗ[R] (Ker L)) : H K 0 ≅ H L 0 :=
  zeroIso K ≪≫ e.toModuleIso ≪≫ (zeroIso L).symm

lemma atZero_apply (e : (Ker K) ≃ₗ[R] (Ker L)) (x : H K 0) :
    (zeroIso L).hom ((atZero e).hom x) = e ((zeroIso K).hom x) := by
  change ((atZero e).hom ≫ (zeroIso L).hom) x = _
  rw [atZero,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  rfl

lemma atZero_compatible (e : (Ker K) ≃ₗ[R] (Ker L)) (f : K ⟶ K) (g : L ⟶ L)
    (h : ∀ x y : Ker K, f.f 0 x.val = y.val → g.f 0 (e x).val = (e y).val) :
    Hmap f 0 ≫ (atZero e).hom = (atZero e).hom ≫ Hmap g 0 := by
  apply ModuleCat.hom_ext
  ext x : 1
  apply (zeroIso L).toLinearEquiv.injective
  apply Subtype.ext
  change ((zeroIso L).hom ((atZero e).hom (Hmap f 0 x))).val =
    ((zeroIso L).hom (Hmap g 0 ((atZero e).hom x))).val
  rw [atZero_apply,zeroIso_apply,atZero_apply]
  exact (h _ _ (zeroIso_apply f x).symm).symm

end IsoComm.V19.Hyper

