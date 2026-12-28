import Proof.V19DepthFamOrderProduct

/-! # Splitting the marked affine plane coordinates over the complex scalar base -/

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

lemma affine_product (f : T →ₐ[ℂ] D) (g : B →ₐ[ℂ] D)
    (h : ∀ (E : Type) [CommRing E] [Algebra ℂ E] (u : T →ₐ[ℂ] E) (v : B →ₐ[ℂ] E),
      ∃! w : D →ₐ[ℂ] E, w.comp f = u ∧ w.comp g = v) :
    IsPullback (contramap f) (contramap g) (scal T) (scal B) := by
  apply pullback_of_tests ((contra_scal f).trans (contra_scal g).symm)
  intro R x y e
  let := (Spec.preimage (x ≫ scal T)).hom.toAlgebra
  have ex : x ≫ scal T = scal R := (Spec.map_preimage _).symm
  obtain ⟨u,hu⟩ := contra_surj x ex
  obtain ⟨v,hv⟩ := contra_surj y (e.symm.trans ex)
  obtain ⟨w,⟨hf,hg⟩,hw⟩ := h R u v
  refine ⟨contramap w,⟨by rw [← contra_comp,hf,hu],by rw [← contra_comp,hg,hv]⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  have ez : z ≫ scal D = scal R := by rw [← contra_scal f,← Category.assoc,hz,ex]
  obtain ⟨t,ht⟩ := contra_surj z ez
  have ht' : t = w := hw t
    ⟨contra_inj (by rw [contra_comp,ht,hz,hu]),contra_inj (by rw [contra_comp,ht,hz',hv])⟩
  rw [← ht,ht']

def insertZ (n m : ℕ) : Coord n →ₐ[ℂ] R n m := rename Sum.inl

def pairCoords (f : R 0 m →ₐ[ℂ] T) (g : Coord n →ₐ[ℂ] T) : R n m →ₐ[ℂ] T :=
  aeval (Sum.elim (fun j => g (X j)) (fun k => f (X (.inr k))))

lemma pair_right (f : R 0 m →ₐ[ℂ] T) (g : Coord n →ₐ[ℂ] T) :
    (pairCoords f g).comp (insertR n m) = f := by
  apply MvPolynomial.algHom_ext
  rintro ((i|i)|k)
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · rw [AlgHom.comp_apply,insertR,rename_X,pairCoords,aeval_X]
    rfl

lemma pair_left (f : R 0 m →ₐ[ℂ] T) (g : Coord n →ₐ[ℂ] T) :
    (pairCoords f g).comp (insertZ n m) = g := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,insertZ,rename_X,pairCoords,aeval_X]
  rfl

theorem plane_product (n m : ℕ) :
    IsPullback (contramap (insertR n m)) (contramap (insertZ n m))
      (scal (R 0 m)) (scal (Coord n)) := by
  apply affine_product
  intro E _ _ f g
  refine ⟨pairCoords f g,⟨pair_right f g,pair_left f g⟩,?_⟩
  rintro t ⟨hf,hg⟩
  apply MvPolynomial.algHom_ext
  rintro (i|k)
  · have h := DFunLike.congr_fun hg (X i)
    rw [AlgHom.comp_apply,insertZ,rename_X] at h
    rw [pairCoords,aeval_X]
    exact h
  · have h := DFunLike.congr_fun hf (X (.inr k))
    rw [AlgHom.comp_apply,insertR,rename_X] at h
    rw [pairCoords,aeval_X]
    exact h

end Global
end IsoComm.V19.Hilb.Frame

