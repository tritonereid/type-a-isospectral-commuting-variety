import Proof.V24PageEdgeMap
import Proof.V24PageZero

/-! # A single surviving column on the first possible diagonal -/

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

variable (K : CochainComplex (Spec R).Modules ℤ) [K.IsStrictlyGE 0] {p m : ℤ}

def EmptyDiagonal (p : ℤ) : Prop := ∀ q, Subsingleton ((couple j i w K).E q p)

omit [K.IsStrictlyGE 0] in
lemma empty_of_terms (h : (couple j i w K).Bounded m)
    (hz : ∀ q b, 0 ≤ q → q+b=p → IsZero ((M j i w b).obj (K.X q))) :
    EmptyDiagonal j i w K p := by
  intro q
  by_cases hq : 0 ≤ q
  · exact ModuleCat.isZero_iff_subsingleton.mp
      ((hz q (p-q) hq (add_sub_cancel q p)).of_iso (initial j i w K q (p-q) p (add_sub_cancel q p)))
  · exact (couple j i w K).first_outside h (.inl (lt_of_not_ge hq)) p

lemma vanish (h : (couple j i w K).Bounded m) (hz : EmptyDiagonal j i w K p) :
    IsZero ((H j i w p).obj (Local.image K)) :=
  (ModuleCat.isZero_iff_subsingleton.mpr
    ((couple j i w K).vanish h (fun q _ => hz q))).of_iso (abutment j i w K p).symm

omit [K.IsStrictlyGE 0] in
lemma concentrated
    (hz : ∀ q b, 0 ≤ q → q < p → q+b=p → IsZero ((M j i w b).obj (K.X q))) :
    (couple j i w K).Concentrated p p := by
  intro q hq hne
  have ht : IsZero ((M j i w (p-q)).obj (K.X q)) := by
    rcases hne.lt_or_gt with e | e
    · exact hz _ _ hq e (add_sub_cancel q p)
    · exact negative j i w (K.X q) (sub_neg.mpr e)
  exact ModuleCat.isZero_iff_subsingleton.mp (ht.of_iso (initial j i w K q (p-q) p (add_sub_cancel q p)))

variable (h : (couple j i w K).Bounded m) (hp : 0 ≤ p)
  (hc : (couple j i w K).Concentrated p p) (hz : EmptyDiagonal j i w K (p-1))

/-- The edge map to the row-zero support cohomology group. -/
def edge : (H j i w p).obj (Local.image K) ⟶ (M j i w 0).obj (K.X p) :=
  (abutment j i w K p).inv ≫
    (couple j i w K).edgeHom h hp hc hz ≫
    (initial j i w K p 0 p (add_zero p)).hom

instance edge_mono : Mono (edge j i w K h hp hc hz) := by
  unfold edge
  infer_instance

/-- The stronger injection into the term, valid since incoming maps
would have to start on a vanishing diagonal. -/
def critical : (H j i w p).obj (Local.image K) ⟶
    (Support.point (R:=R) (j (i w))).obj (K.X p) :=
  edge j i w K h hp hc hz ≫ (inclusion j i w).app _

instance critical_mono : Mono (critical j i w K h hp hc hz) := by
  unfold critical
  infer_instance

variable {K}

lemma critical_nat (f : K ⟶ K) :
    (H j i w p).map (Local.imageMap f) ≫ critical j i w K h hp hc hz =
      critical j i w K h hp hc hz ≫ (Support.point (R:=R) (j (i w))).map (f.f p) := by
  exact (couple j i w K).edge_map h hp hc hz
    (Local.coupleMap (derived j i) (read j i w) f) (abutment j i w K p)
    (initial j i w K p 0 p (add_zero p)) ((inclusion j i w).app (K.X p))
    ((H j i w p).map (Local.imageMap f)) ((M j i w 0).map (f.f p))
    ((Support.point (R:=R) (j (i w))).map (f.f p))
    (Local.abutment_nat (derived j i) (read j i w) f p)
    (Local.initial_nat (derived j i) (read j i w) p 0 p (add_zero p) f)
    ((inclusion j i w).naturality (f.f p))

end IsoComm.V23.Page.Supports
