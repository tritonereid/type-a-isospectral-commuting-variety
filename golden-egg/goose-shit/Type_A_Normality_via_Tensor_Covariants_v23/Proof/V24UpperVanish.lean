import Proof.V24UpperExact
import Proof.V24UpperFixed

/-! # Stalkwise criteria for the restricted cohomology sheaf
and its subsheaf of fixed sections -/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable (X : Scheme.{0}) {Z Y : TopCat.{0}} (f : Y ⟶ X.toTopCat) (g : Z ⟶ Y)
variable (a : ℤ) {K : DerivedCategory X.Modules} {ι : Type}

theorem restrictedH_zero (K : DerivedCategory X.Modules)
    (h : ∀ z : Z, Subsingleton ↥(((ambientH X a) ⋙ stalk (f (g z))).obj K)) :
    IsZero ((restrictedH X f g a).obj K) :=
  (double_isZero f g ((ambientH X a).obj K) h).of_iso ((restrictIso X f g a).app K)

theorem restrictedH_fixed (u : ι → (K ⟶ K))
    (h : ∀ z : Z, Subsingleton
      (Fixed (fun i => ((ambientH X a) ⋙ stalk (f (g z))).map (u i)))) :
    IsZero (fixedSheaf (fun i => (restrictedH X f g a).map (u i))) := by
  apply fixed_isZero
  intro z
  exact fixed_iso ((readStalk X f g a z).app K)
    (fun i => (readStalk X f g a z).hom.naturality (u i)) (h z)

end IsoComm.V23.Upper
