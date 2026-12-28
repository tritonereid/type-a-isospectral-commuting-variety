import Proof.V19DepthImageH
import Proof.V19Cech

/-! # Bounds for cubes and Čech complexes -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {K L : Complex R}

lemma subsingleton_above {d : ℕ} (X : Cx.Cube R d) (i : ℕ) (hi : d < i) :
    Subsingleton (X.Term i) := by
  refine ⟨fun x y => funext fun E => ?_⟩
  have h := Finset.card_le_univ E.val
  rw [E.property,Fintype.card_fin] at h
  exact (hi.not_ge h).elim

lemma le_cube {d : ℕ} (X : Cx.Cube R d) : (image X.complex).IsLE d :=
  le_image X.complex d fun i hi =>
    ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_above X i hi)

lemma le_cover {M : Type} [AddCommGroup M] [Module R M] {d : ℕ} (X : Cech.Cover R M d) :
    (image X.complex).IsLE d :=
  le_image X.complex d fun i hi =>
    ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_above X.cube (i+1) (by omega))

end IsoComm.V19.Hyper
