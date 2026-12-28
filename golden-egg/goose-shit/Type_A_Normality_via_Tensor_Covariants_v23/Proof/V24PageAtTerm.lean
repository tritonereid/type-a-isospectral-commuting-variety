import Proof.V24PageAssociated
import Proof.V24PageCritical

/-! # Recovering the actual stalk of the term of an affine complex -/

noncomputable section
namespace IsoComm.V23.Page.Supports
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

variable {R : CommRingCat.{0}} {Y W : Scheme.{0}} (j : Y ⟶ Spec R) [IsOpenImmersion j]
  (i : W ⟶ Y) [IsClosedImmersion i] (w : W)

open V19 V19.Hyper
variable (K : Hyper.Complex R) {m : ℤ} (d : ℕ)
  (h : (couple j i w (Affine.sheafify K)).Bounded m)
  (hc : (couple j i w (Affine.sheafify K)).Concentrated d d)
  (hz : EmptyDiagonal j i w (Affine.sheafify K) (d-1))

def firstTerm (b : ℤ) :
    ((spectral j i w (Affine.sheafify K)).page 1).X (d,b) ≅
      (M j i w b).obj (tilde (K.X d)) :=
  first j i w _ d b ≪≫ (M j i w b).mapIso (readDegree K d)

/-- Canonical monomorphism from the abutment to the stalk of the term in
the unique contributing column. -/
def toTerm : (H j i w d).obj (Comparison.associatedPlus K) ⟶
    (Support.point (R:=R) (j (i w))).obj (tilde (K.X d)) :=
  critical j i w (Affine.sheafify K) h (Int.natCast_nonneg d) hc hz ≫
    (Support.point (R:=R) (j (i w))).map (readDegree K d).hom

instance toTerm_mono : Mono (toTerm j i w K d h hc hz) := by
  unfold toTerm
  infer_instance

lemma toTerm_nat (f : K ⟶ K) :
    (H j i w d).map (Local.imageMap (Affine.onChains f)) ≫ toTerm j i w K d h hc hz =
      toTerm j i w K d h hc hz ≫
        (Support.point (R:=R) (j (i w))).map (tilde.map (f.f d)) := by
  rw [toTerm,← Category.assoc,critical_nat j i w h (Int.natCast_nonneg d) hc hz (Affine.onChains f),
    Category.assoc,← Functor.map_comp,readDegree_nat d f,Functor.map_comp,Category.assoc]

end IsoComm.V23.Page.Supports
