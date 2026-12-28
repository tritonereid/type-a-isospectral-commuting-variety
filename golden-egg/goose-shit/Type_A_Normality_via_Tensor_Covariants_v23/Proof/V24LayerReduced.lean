import Proof.V24LayerScheme
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Reduced induced scheme structure and the previous open set -/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

instance reduced (n m r : ℕ) : AlgebraicGeometry.IsReduced (closed n m r) := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
    (cut n m r).subschemeCover.openCover).mpr
  intro V
  change (stage n m r).affineOpens at V
  change AlgebraicGeometry.IsReduced
    (Spec (.of (Γ(stage n m r, V) ⧸ (cut n m r).ideal V)))
  rw [affine_isReduced_iff]
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [cut,Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

lemma monotone {a b : ℕ} (h : a ≤ b) : U n m a ≤ U n m b :=
  fun _ h' => le_trans h' h

def previousIso (n m r : ℕ) : (previous n m r).toScheme ≅ stage n m (r-1) :=
  Scheme.Opens.isoOfLE (monotone (Nat.sub_le r 1))

lemma previous_comp :
    (previousIso n m r).hom ≫ (U n m (r-1)).ι = (previous n m r).ι ≫ (U n m r).ι :=
  Scheme.Opens.isoOfLE_hom_ι _

end IsoComm.V23.Layers
