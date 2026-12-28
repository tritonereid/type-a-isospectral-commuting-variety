import Proof.V19DepthFamClassifies

/-! # The glued Hilbert scheme represents the length-m plane Hilbert functor -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

theorem exists_family (F : Points n m T) :
    ∃ P : Families n m T, Classifies F P.val := by
  obtain ⟨s,hs,ht,hc⟩ := point_cover F
  choose S a f hf using hc
  let P := fun i : s => value (a i) (f i)
  have h : Compatible s P := by
    intro i j B _ _ u v e
    unfold P
    rw [value_push,value_push,← chart_eq,← chart_pull,← chart_pull,hf,hf,pull_comp,pull_comp,e]
  obtain ⟨Q,hQ,_⟩ := h.glue hs ht
  have he : Classifies F Q := by
    apply Classifies.of_cover ht
    intro i
    rw [hQ,← hf]
    exact chart_classifies _ _
  exact ⟨⟨Q,he.good⟩,he⟩

theorem exists_point (P : Families n m T) :
    ∃ F : Points n m T, Classifies F P.val := by
  obtain ⟨s,hs,hc⟩ := P.property.locally
  choose S a f hf using hc
  let F := fun i : s => chart (a i) (f i)
  have h : Agree F := by
    intro i j B _ _ u v e
    unfold F
    rw [chart_pull,chart_pull,chart_eq,← value_push,← value_push,← hf,← hf,
      Family.push_comp,Family.push_comp,e]
  obtain ⟨G,hG,_⟩ := glue_points F hs h
  refine ⟨G,Classifies.of_cover hs fun i => ?_⟩
  rw [hG,hf]
  exact chart_classifies _ _

/-- An affine complex test scheme maps to the glued base precisely by
giving a finite locally free plane quotient of rank m and n ordered
spectator points. For n = 0 this is the ordinary Hilbert functor. -/
def classify (n m : ℕ) (T : Type) [CommRing T] [Algebra ℂ T] :
    Points n m T ≃ Families n m T where
  toFun F := (exists_family F).choose
  invFun P := (exists_point P).choose
  left_inv F := Classifies.unique_point
    (exists_point (exists_family F).choose).choose_spec (exists_family F).choose_spec
  right_inv P := Subtype.ext (Classifies.unique_data
    (exists_family (exists_point P).choose).choose_spec (exists_point P).choose_spec)

lemma classifies (F : Points n m T) : Classifies F (classify n m T F).val :=
  (exists_family F).choose_spec

lemma classify_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (classify n m T (chart a f)).val = value a f :=
  Classifies.unique_data (classifies _) (chart_classifies a f)

theorem classify_natural (F : Points n m T) (g : T →ₐ[ℂ] B) :
    (classify n m B (pull F g)).val = (classify n m T F).val.push g :=
  Classifies.unique_data (classifies _) (Classifies.natural (classifies F) g)

end Global
end IsoComm.V19.Hilb.Frame

