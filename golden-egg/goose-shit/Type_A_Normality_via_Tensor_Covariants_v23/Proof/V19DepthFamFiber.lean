import Proof.V19DepthFamLift

/-! # Identification of every pullback of the universal family with its specified quotient -/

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

namespace Universal
set_option backward.isDefEq.respectTransparency.types false

variable (F : Points 0 m T)

lemma affine_lift (R : CommRingCat.{0}) (f : Spec R ⟶ aff T) (g : Spec R ⟶ scheme m)
    (h : f ≫ F.val = g ≫ projection m) :
    ∃! v : Spec R ⟶ aff (Q (ideal F)),
      v ≫ contramap (coeffs (ideal F)) = f ∧ v ≫ toUniversal F = g := by
  let := (Spec.preimage (f ≫ scal T)).hom.toAlgebra
  have he : f ≫ scal T = scal R := (Spec.map_preimage _).symm
  obtain ⟨u,hu⟩ := contra_surj f he
  have eg : (g ≫ into m) ≫ Glued.structureMap 1 m = scal R := by
    rw [← forget_scal 1 m,← Category.assoc,Category.assoc g]
    change (g ≫ projection m) ≫ Glued.structureMap 0 m = _
    rw [← h,Category.assoc,F.property,he]
  let G : Points 1 m R := ⟨g ≫ into m,eg⟩
  have hg : forgetPoint G = pull F u := by
    apply Subtype.ext
    change (g ≫ into m) ≫ forget 1 m = contramap u ≫ F.val
    rw [Category.assoc,hu,h]
    rfl
  have hz : incidenceOn 0 (.of R) G.val = ⊥ := (incidence m (0 : Fin 1)).vanish g
  obtain ⟨w,⟨hw,hW⟩,hw'⟩ := exists_over F u G hg hz
  refine ⟨contramap w,⟨by rw [← contra_comp,hw,hu],?_⟩,?_⟩
  · apply (cancel_mono (into m)).mp
    rw [Category.assoc,toUniversal_into]
    exact congrArg Subtype.val hW
  · rintro v ⟨hv,hV⟩
    have ev : v ≫ scal (Q (ideal F)) = scal R := by
      rw [← contra_scal (coeffs (ideal F)),← Category.assoc,hv,he]
    obtain ⟨z,hz⟩ := contra_surj v ev
    have e : z = w := by
      apply hw'
      refine ⟨contra_inj (by rw [contra_comp,hz,hv,hu]),?_⟩
      apply Subtype.ext
      change contramap z ≫ (generic F).val = g ≫ into m
      rw [hz,← toUniversal_into,← Category.assoc,hV]
    rw [← hz,e]

/-- Over every affine complex test scheme, the pullback of the
universal closed family is exactly the specified quotient algebra. -/
theorem cartesian :
    IsPullback (contramap (coeffs (ideal F))) (toUniversal F) F.val (projection m) :=
  pullback_of_tests (toUniversal_projection F).symm (affine_lift F)

end Universal
end Global
end IsoComm.V19.Hilb.Frame

