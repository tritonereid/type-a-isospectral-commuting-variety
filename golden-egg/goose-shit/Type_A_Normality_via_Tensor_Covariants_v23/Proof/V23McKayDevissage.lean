import Proof.V23McKaySerre

/-!
# Dévissage by canonical truncations

A triangulated, isomorphism-closed property that holds for every
degree-zero object of a wide subcategory holds on all bounded objects with
cohomology in that class. The same argument in the bounded-below
category reduces finiteness of the derived transform to the heart.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits DerivedCategory Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] [Abelian C]
  (P : ObjectProperty C) [Wide P]
  (Q : ObjectProperty (DerivedCategory C)) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

lemma cohomologyIn_truncGE (Y : DerivedCategory C) (b : ℤ) (h : cohomologyIn P Y) :
    cohomologyIn P ((TStructure.t.truncGE b).obj Y) := by
  let T := (TStructure.t.triangleLTGE b).obj Y
  have hT := TStructure.t.triangleLTGE_distinguished b Y
  intro i
  by_cases hi : i < b
  · exact P.prop_of_isZero (isZero_of_isGE _ b i hi)
  · have hm : Epi ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i+1)).mpr
        ((isZero_of_isLE T.obj₁ (b-1) (i+1) (by omega)).eq_of_tgt _ _)
    have hn : Mono ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT i).mpr
        ((isZero_of_isLE T.obj₁ (b-1) i (by omega)).eq_of_src _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₂)
    exact P.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₂)) (h i)

lemma cohomologyIn_truncLT (Y : DerivedCategory C) (b : ℤ) (h : cohomologyIn P Y) :
    cohomologyIn P ((TStructure.t.truncLT b).obj Y) :=
  (cohomologyIn P).ext_of_isTriangulatedClosed₁ _ (TStructure.t.triangleLTGE_distinguished b Y)
    h (cohomologyIn_truncGE P Y b h)

variable (h₀ : ∀ X, P X → Q ((singleFunctor C 0).obj X))
include h₀

lemma of_concentrated (Y : DerivedCategory C) (n : ℤ) [Y.IsGE n] [Y.IsLE n]
    (h : cohomologyIn P Y) : Q Y := by
  obtain ⟨X,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  have hX := P.prop_of_iso ((homologyFunctor C n).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso C n).app X) (h n)
  exact Q.prop_of_iso (((singleFunctors C).shiftIso (-n) n 0 (by omega)).app X ≪≫ e.symm)
    (Q.le_shift (-n) _ (h₀ X hX))

lemma of_bounded_aux (a : ℤ) (d : ℕ) (Y : DerivedCategory C) (b : ℤ)
    [Y.IsGE a] [Y.IsLE b] (h : cohomologyIn P Y) (hd : b ≤ a + d) : Q Y := by
  induction d generalizing Y b with
  | zero =>
    have : Y.IsLE a := TStructure.t.isLE_of_le Y b a (by omega)
    exact of_concentrated P Q h₀ Y a h
  | succ d ih =>
    refine Q.ext_of_isTriangulatedClosed₂ _ (TStructure.t.triangleLTGE_distinguished b Y) ?_ ?_
    · exact ih ((TStructure.t.truncLT b).obj Y) (b-1) (cohomologyIn_truncLT P Y b h)
        (by omega)
    · exact of_concentrated P Q h₀ ((TStructure.t.truncGE b).obj Y) b
        (cohomologyIn_truncGE P Y b h)

theorem of_bounded : bounded P ≤ Q := by
  rintro Y ⟨⟨a,_⟩,⟨b,_⟩,h⟩
  exact of_bounded_aux P Q h₀ a (b-a).toNat Y b h (by omega)

omit h₀ in
theorem of_source (Q : ObjectProperty (DerivedCategory.Plus C)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (h : ∀ X, P X → Q (origin X)) : source P ≤ Q := by
  intro Y hY
  obtain ⟨Z,hZ,⟨e⟩⟩ := of_bounded P (Q.map DerivedCategory.Plus.ι)
    (fun X hX => ⟨origin X, h X hX, ⟨Iso.refl _⟩⟩) (DerivedCategory.Plus.ι.obj Y) hY
  exact Q.prop_of_iso (DerivedCategory.Plus.ι.preimageIso e) hZ

omit h₀ in
theorem finite_of_heart [EnoughInjectives C] {A : Type} [Ring A] [IsNoetherianRing A]
    (T : C) (ρ : A →+* (End T)ᵐᵒᵖ)
    (h : ∀ X, P X → finiteBounded A ((transform T ρ).obj (origin X))) :
    source P ≤ (finiteBounded A).inverseImage (transform T ρ) :=
  of_source P _ h

end IsoComm.V23.McKay
