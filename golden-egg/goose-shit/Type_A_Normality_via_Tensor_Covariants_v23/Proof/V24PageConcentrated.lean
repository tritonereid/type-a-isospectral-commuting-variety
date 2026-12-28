import Proof.V24PageBounds

/-! # The abutment below and at the critical degree -/

noncomputable section
namespace IsoComm.V23.Page.Layer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

open V19 V19.Hilb V19.Hilb.Compare V19.Cx V19.Stratum Layers
open scoped IsoComm.V23.Sheaves
variable {n m r : ℕ} (w : closed n m r)

variable (hr : 0 < r)

include hr in
lemma diagonal (a : ℤ) (ha : a < r) :
    Supports.EmptyDiagonal (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m) a := by
  apply Supports.empty_of_terms (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m) (bounded w)
  intro q b hq hab
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le hq
  exact ((term_bounds w hr d).1 b (by omega)).of_iso
    ((M w b).mapIso (readDegree (R:=Sheaves.ring n m) (C n m) d))

include hr in
lemma below (a : ℤ) (ha : a < r) :
    IsZero ((H w a).obj (Comparison.covPlus n m)) :=
  Supports.vanish (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m)
    (bounded w) (diagonal w hr a ha)

include hr in
lemma concentrated (hz : Distinct w) : (couple w).Concentrated r r := by
  apply Supports.concentrated (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m)
  intro q b hq hqr hab
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le hq
  exact ((term_bounds w hr d).2 hz b (by omega)).of_iso
    ((M w b).mapIso (readDegree (R:=Sheaves.ring n m) (C n m) d))

include hr in
lemma prior :
    Supports.EmptyDiagonal (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m)
      ((r:ℤ)-1) :=
  diagonal w hr _ (by omega)

end IsoComm.V23.Page.Layer
