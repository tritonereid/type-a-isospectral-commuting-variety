import Proof.V19DepthFamMaps

/-! # The chart projections recover the ideal and the spectator coordinates -/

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

def forgetPoint (F : Points n m T) : Points 0 m T :=
  ⟨F.val ≫ forget n m,by rw [Category.assoc,forget_scal,F.property]⟩

lemma forget_pull (F : Points n m T) (g : T →ₐ[ℂ] B) :
    pull (forgetPoint F) g = forgetPoint (pull F g) :=
  Subtype.ext (Category.assoc _ _ _).symm

lemma forget_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    forgetPoint (chart a f) = chart (erasePoints a) (f.comp (insertA S)) := by
  apply Subtype.ext
  change (contramap f ≫ Glued.baseMap S _) ≫ forget n m =
    contramap (f.comp (insertA S)) ≫ _
  rw [Category.assoc,baseMap_forget,contra_comp,Category.assoc]
  rfl

lemma forget_ideal_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (hilbert m T (forgetPoint (chart a f))).val =
      (classify n m T (chart a f)).val.I := by
  rw [forget_chart,hilbert_chart,classify_chart]
  change _ = (point a f).1.val
  rw [point_ideal,← family_expand a,← insertA_eq a,Ideal.map_map]
  exact congrArg (fun e => (family (erasePoints a)).map e)
    (RingHom.ext fun p => (MvPolynomial.map_map (insertA S).toRingHom f.toRingHom p).symm)

theorem forget_ideal (F : Points n m T) :
    (hilbert m T (forgetPoint F)).val = (classify n m T F).val.I := by
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  have e (i : s) : (hilbert m T (forgetPoint F)).val.map (pm (localMap i.val)) =
      (classify n m T F).val.I.map (pm (localMap i.val)) := by
    obtain ⟨S,a,f,hf⟩ := hc i
    change _ = ((classify n m T F).val.push (localMap i.val)).I
    rw [← classify_natural,pm,← hilbert_natural,forget_pull,← hf]
    exact forget_ideal_chart _ _
  exact le_antisymm (local_le hs _ _ (fun i => (e i).le))
    (local_le hs _ _ (fun i => (e i).ge))

def coordinates (P : Family n T) : Coord n →ₐ[ℂ] T := aeval (Sum.elim P.x P.y)

lemma coordinates_push (P : Family n T) (g : T →ₐ[ℂ] B) :
    coordinates (P.push g) = g.comp (coordinates P) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,coordinates,coordinates,aeval_X,aeval_X]
  cases i <;> rfl

lemma coordinates_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    coordinates (value a f) = f.comp (markRing S) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,coordinates,markRing,aeval_X,aeval_X]
  cases i <;> rfl

lemma mark_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (chart a f).val ≫ mark n m = contramap (coordinates (classify n m T (chart a f)).val) := by
  rw [classify_chart,coordinates_chart,contra_comp]
  change (contramap f ≫ Glued.baseMap S _) ≫ mark n m = _
  rw [Category.assoc,baseMap_mark]

theorem mark_coordinates (F : Points n m T) :
    F.val ≫ mark n m = contramap (coordinates (classify n m T F).val) := by
  obtain ⟨s,_,hs,hc⟩ := point_cover F
  apply (principal hs).hom_ext
  intro i
  let g := localMap (s := (show ↥s from i).val)
  obtain ⟨S,a,f,hf⟩ := hc i
  change contramap g ≫ F.val ≫ mark n m =
    contramap g ≫ contramap (coordinates (classify n m T F).val)
  rw [← Category.assoc,← contra_comp,← coordinates_push,← classify_natural]
  change (pull F g).val ≫ mark n m = _
  rw [← hf]
  exact mark_chart _ _

end Global
end IsoComm.V19.Hilb.Frame

