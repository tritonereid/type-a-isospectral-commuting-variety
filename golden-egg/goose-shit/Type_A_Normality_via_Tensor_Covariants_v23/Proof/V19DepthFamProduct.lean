import Proof.V19DepthFamProjections
import Proof.V19DepthFamCartesian

/-! # The marked Hilbert scheme is the product with the ordered spectator planes -/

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

def combine (P : Ideals m T) (g : Coord n →ₐ[ℂ] T) : Families n m T :=
  ⟨⟨P.val,fun i => g (X (.inl i)),fun i => g (X (.inr i))⟩,P.property⟩

lemma combine_coord (P : Ideals m T) (g : Coord n →ₐ[ℂ] T) :
    coordinates (combine P g).val = g := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [coordinates,aeval_X]
  cases i <;> rfl

lemma combine_eq (P : Ideals m T) (g : Coord n →ₐ[ℂ] T) (Q : Families n m T)
    (h : Q.val.I = P.val) (e : coordinates Q.val = g) : Q = combine P g := by
  subst g
  apply Subtype.ext
  refine Family.ext h (funext fun i => ?_) (funext fun i => ?_)
  · exact (aeval_X (Sum.elim Q.val.x Q.val.y) (Sum.inl i)).symm
  · exact (aeval_X (Sum.elim Q.val.x Q.val.y) (Sum.inr i)).symm

lemma product_points (F : Points 0 m T) (g : Coord n →ₐ[ℂ] T) :
    ∃! H : Points n m T, forgetPoint H = F ∧ H.val ≫ mark n m = contramap g := by
  let P := hilbert m T F
  let H := (classify n m T).symm (combine P g)
  have he : classify n m T H = combine P g := (classify n m T).apply_symm_apply _
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · apply (hilbert m T).injective
    apply Subtype.ext
    rw [forget_ideal,he]
    rfl
  · rw [mark_coordinates,he,combine_coord]
  · rintro K ⟨hK,hg⟩
    apply (classify n m T).injective
    rw [he]
    apply combine_eq
    · rw [← forget_ideal,hK]
    · apply contra_inj
      rw [← mark_coordinates,hg]

lemma product_affine (R : CommRingCat.{0}) (F : Spec R ⟶ Glued.base 0 m)
    (g : Spec R ⟶ aff (Coord n)) (h : F ≫ Glued.structureMap 0 m = g ≫ scal (Coord n)) :
    ∃! u : Spec R ⟶ Glued.base n m, u ≫ forget n m = F ∧ u ≫ mark n m = g := by
  let := (Spec.preimage (F ≫ Glued.structureMap 0 m)).hom.toAlgebra
  have e : F ≫ Glued.structureMap 0 m = scal R := (Spec.map_preimage _).symm
  obtain ⟨f,hf⟩ := contra_surj g (h.symm.trans e)
  obtain ⟨H,⟨hH,hg⟩,hu⟩ := product_points (⟨F,e⟩ : Points 0 m R) f
  refine ⟨H.val,⟨congrArg Subtype.val hH,hg.trans hf⟩,?_⟩
  rintro K ⟨hk,hk'⟩
  have he : K ≫ Glued.structureMap n m = scal R := by
    rw [← forget_scal,← Category.assoc,hk,e]
  exact congrArg Subtype.val (hu ⟨K,he⟩ ⟨Subtype.ext hk,hk'.trans hf.symm⟩)

theorem marked_product (n m : ℕ) :
    IsPullback (forget n m) (mark n m) (Glued.structureMap 0 m) (scal (Coord n)) :=
  pullback_of_tests ((forget_scal n m).trans (mark_scal n m).symm) product_affine

def productIso (n m : ℕ) :
    Glued.base n m ≅ pullback (Glued.structureMap 0 m) (scal (Coord n)) :=
  (marked_product n m).isoPullback

end Global
end IsoComm.V19.Hilb.Frame

