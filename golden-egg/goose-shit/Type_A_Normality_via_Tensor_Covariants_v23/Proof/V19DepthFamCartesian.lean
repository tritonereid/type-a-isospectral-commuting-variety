import Proof.V19DepthFamSchemeGlue

/-! # Recognizing a Cartesian square on affine test schemes -/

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

variable {X Y A Z : Scheme.{0}}

lemma iso_of_tests (f : X ⟶ Y) (h : ∀ R : CommRingCat.{0},
    Function.Bijective (fun g : Spec R ⟶ X => g ≫ f)) : IsIso f := by
  have : Mono f := by
    constructor
    intro T g k e
    apply affine_test
    intro R u
    exact (h R).1 (by dsimp only; rw [Category.assoc,Category.assoc,e])
  let V := Y.affineCover
  have hx (i : V.I₀) : ∃ u : V.X i ⟶ X, u ≫ f = V.f i := by
    let e := (V.X i).isoSpec
    obtain ⟨g,hg⟩ := (h _).2 (e.inv ≫ V.f i)
    change g ≫ f = _ at hg
    exact ⟨e.hom ≫ g,by rw [Category.assoc,hg,e.hom_inv_id_assoc]⟩
  choose u hu using hx
  have e (i j : V.I₀) :
      pullback.fst (V.f i) (V.f j) ≫ u i = pullback.snd (V.f i) (V.f j) ≫ u j := by
    apply (cancel_mono f).mp
    rw [Category.assoc,Category.assoc,hu,hu,pullback.condition]
  let g := V.glueMorphisms u e
  have hg : g ≫ f = 𝟙 _ := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc,show V.f i ≫ g = u i from V.ι_glueMorphisms _ _ i,
      hu,Category.comp_id]
  exact ⟨⟨g,(cancel_mono f).mp (by rw [Category.assoc,hg,Category.comp_id,Category.id_comp]),hg⟩⟩

theorem pullback_of_tests {a : A ⟶ X} {b : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g)
    (h : ∀ (R : CommRingCat.{0}) (x : Spec R ⟶ X) (y : Spec R ⟶ Y),
      x ≫ f = y ≫ g → ∃! u : Spec R ⟶ A, u ≫ a = x ∧ u ≫ b = y) :
    IsPullback a b f g := by
  let e := pullback.lift a b w
  have he₁ : e ≫ pullback.fst f g = a := pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd f g = b := pullback.lift_snd _ _ _
  have : IsIso e := by
    apply iso_of_tests
    intro R
    constructor
    · intro u v huv
      apply (h R (v ≫ a) (v ≫ b) (by rw [Category.assoc,Category.assoc,w])).unique
        _ ⟨rfl,rfl⟩
      change u ≫ e = v ≫ e at huv
      constructor
      · rw [← he₁,← Category.assoc,← Category.assoc,huv]
      · rw [← he₂,← Category.assoc,← Category.assoc,huv]
    · intro v
      obtain ⟨u,⟨hu,hv⟩,_⟩ := h R (v ≫ pullback.fst f g) (v ≫ pullback.snd f g)
        (by rw [Category.assoc,Category.assoc,pullback.condition])
      refine ⟨u,pullback.hom_ext ?_ ?_⟩
      · dsimp only
        rw [Category.assoc,he₁,hu]
      · dsimp only
        rw [Category.assoc,he₂,hv]
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso e) he₁ he₂

end Global
end IsoComm.V19.Hilb.Frame

