import Proof.V19DepthFamCover

/-! # Descent of test morphisms through principal affine covers -/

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

lemma affine_test {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : ∀ (B : CommRingCat.{0}) (u : Spec B ⟶ X), u ≫ f = u ≫ g) :
    f = g := by
  apply X.affineCover.hom_ext
  intro i
  let e := (X.affineCover.X i).isoSpec
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc,← Category.assoc]
  exact h _ (e.inv ≫ X.affineCover.f i)

variable {s : Set T} (F : ∀ i : s, Points n m (Localization.Away i.val))

def Agree : Prop :=
  ∀ (i j : s) {B : Type} [CommRing B] [Algebra ℂ B]
    (f : Localization.Away i.val →ₐ[ℂ] B) (g : Localization.Away j.val →ₐ[ℂ] B),
    f.comp (localMap i.val) = g.comp (localMap j.val) → pull (F i) f = pull (F j) g

lemma square_points (h : Agree F) (i j : s) (B : CommRingCat.{0})
    (u : Spec B ⟶ aff (Localization.Away i.val)) (v : Spec B ⟶ aff (Localization.Away j.val))
    (e : u ≫ contramap (localMap i.val) = v ≫ contramap (localMap j.val)) :
    u ≫ (F i).val = v ≫ (F j).val := by
  let w := u ≫ scal (Localization.Away i.val)
  let := (Spec.preimage w).hom.toAlgebra
  have eu : u ≫ scal (Localization.Away i.val) = scal B := (Spec.map_preimage w).symm
  have ev : v ≫ scal (Localization.Away j.val) = scal B := by
    rw [← contra_scal (localMap j.val),← Category.assoc,← e,Category.assoc,contra_scal,eu]
  obtain ⟨f,hf⟩ := contra_surj u eu
  obtain ⟨g,hg⟩ := contra_surj v ev
  rw [← hf,← hg,← contra_comp,← contra_comp] at e
  rw [← hf,← hg]
  exact congrArg Subtype.val (h i j f g (contra_inj e))

lemma square_all (h : Agree F) (i j : s) :
    pullback.fst (contramap (localMap i.val)) (contramap (localMap j.val)) ≫ (F i).val =
    pullback.snd (contramap (localMap i.val)) (contramap (localMap j.val)) ≫ (F j).val := by
  apply affine_test
  intro B u
  rw [← Category.assoc,← Category.assoc]
  exact square_points F h i j B _ _ (by rw [Category.assoc,Category.assoc,pullback.condition])

theorem glue_points (hs : Ideal.span s = ⊤) (h : Agree F) :
    ∃! G : Points n m T, ∀ i : s, pull G (localMap i.val) = F i := by
  let V := principal hs
  let f : ∀ i : V.I₀, V.X i ⟶ Glued.base n m := fun i => (F i).val
  have hf : ∀ i j : V.I₀, pullback.fst (V.f i) (V.f j) ≫ f i =
      pullback.snd (V.f i) (V.f j) ≫ f j := square_all F h
  let G := V.glueMorphisms f hf
  have hg (i : V.I₀) : V.f i ≫ G = f i := V.ι_glueMorphisms f hf i
  have he : G ≫ Glued.structureMap n m = scal T := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc,hg]
    exact (F i).property.trans (contra_scal (localMap i.val)).symm
  let H : Points n m T := ⟨G,he⟩
  have e (i : s) : pull H (localMap i.val) = F i := Subtype.ext (hg i)
  exact ⟨H,e,fun K hK => points_ext hs fun i => (hK i).trans (e i).symm⟩

end Global
end IsoComm.V19.Hilb.Frame

