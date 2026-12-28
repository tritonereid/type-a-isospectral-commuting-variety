import Proof.V19CxModelMap
import Proof.V19DepthImage

/-!
# Derived comparison for tensor models
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open Cx Cech CategoryTheory
open scoped Classical

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {t : ℕ}
  {X : Cover A M t}


open Hyper DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Model
variable (Y : Model X) (u : X.cube.Hom X.cube)

def derived : image Y.complex ≅ image X.complex :=
  (imageFunctor _).mapIso Y.chainIso

lemma derived_natural : imageMap (Y.chainEnd u) ≫ Y.derived.hom =
    Y.derived.hom ≫ imageMap (cochainMap u) := by
  change imageMap (Y.chainEnd u) ≫ imageMap Y.chainIso.hom =
    imageMap Y.chainIso.hom ≫ imageMap (cochainMap u)
  rw [← imageMap_comp,← imageMap_comp,Y.chain_natural]

theorem comparison_action {Z : Hyper.D A} (e : Z ≅ image X.complex)
    (a : Z ⟶ Z) (h : a ≫ e.hom = e.hom ≫ imageMap (cochainMap u)) :
    a ≫ (e ≪≫ Y.derived.symm).hom = (e ≪≫ Y.derived.symm).hom ≫ imageMap (Y.chainEnd u) := by
  apply (cancel_mono Y.derived.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Y.derived_natural,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id,h]

end Model

end IsoComm.V19.Hilb.External

