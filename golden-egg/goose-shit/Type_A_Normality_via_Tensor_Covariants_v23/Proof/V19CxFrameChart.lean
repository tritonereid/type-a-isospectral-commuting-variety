import Proof.V19CxFrameBasis

/-!
# Equivalence between framed columns and finite free plane quotients
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


namespace BasisAt
variable {I : Ideal (Plane T)} {b : Box m} (h : BasisAt I b)

def table : Data m T where
  X := (h.action (MvPolynomial.X 0)).toMatrix'
  Y := (h.action (MvPolynomial.X 1)).toMatrix'
  c p q := h.coordinates (mon p q)
  xcol p q := by rw [h.act]; unfold mon; congr 1; ring
  ycol p q := by rw [h.act]; unfold mon; congr 1; ring
  comm := h.mul_commute _ _

lemma table_col (p q : ℕ) : h.table.c p q = h.coordinates (mon p q) := rfl

lemma table_normalized : h.table.Normalized b := by
  intro j
  rw [h.table_col,← combine_single,h.coordinates_combine]

lemma table_normal (f : Plane T) : h.table.normal f = h.coordinates f := by
  induction f using plane_induction with
  | h p q => rw [Data.normal_mon,h.table_col]
  | a x y hx hy => rw [map_add,map_add,hx,hy]
  | s r x hx => rw [map_smul,map_smul,hx]

lemma table_ideal : h.table.ideal = I := by
  ext f
  rw [Data.mem_ideal,h.table_normal,h.coordinates_zero]

lemma table_unit (d : Box m) (g : BasisAt I d) : IsUnit (h.table.columns d).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  intro w
  obtain ⟨u,hu,-⟩ := g (combine b w)
  refine ⟨u,?_⟩
  rw [← Data.normal_combine,h.table_normal]
  rw [← h.coordinates_zero,map_sub,h.coordinates_combine,sub_eq_zero] at hu
  exact hu.symm

end BasisAt

lemma Data.normal_unique (D : Data m T) {b : Box m} (h : D.Normalized b)
    (g : BasisAt D.ideal b) (f : Plane T) : D.normal f = g.coordinates f := by
  have he := D.mem_ideal.mp (g.remainder f)
  rw [map_sub,D.normalized_combine h,sub_eq_zero] at he
  exact he

lemma Data.ideal_eq_of_col (D E : Data m T) (h : ∀ p q, D.c p q = E.c p q) :
    D.ideal = E.ideal := by
  have he : D.normal = E.normal := by
    apply LinearMap.ext
    intro f
    induction f using plane_induction with
    | h p q => rw [D.normal_mon,E.normal_mon,h]
    | a x y hx hy => rw [map_add,map_add,hx,hy]
    | s r x hx => rw [map_smul,map_smul,hx]
  ext f
  rw [D.mem_ideal,E.mem_ideal,he]


namespace Chart
variable (I : Chart S T) (a : ↥S)

def table : Data m T := (I.property a).table

lemma table_ideal : (I.table a).ideal = I.val := (I.property a).table_ideal

lemma table_plus : (I.table a).Plus a :=
  ⟨(I.property a).table_normalized,fun j => (I.property a).table_unit (box j) (I.property j)⟩

include a in
lemma finite_free : Nonempty ((Fin m → T) ≃ₗ[T] Plane T ⧸ I.val) :=
  ⟨(I.property a).basisEquiv⟩

end Chart

end IsoComm.V19.Hilb.Frame

