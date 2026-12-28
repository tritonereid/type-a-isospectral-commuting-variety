import Proof.V24LocIsos

/-! # Naturality of the boundary in localization

The unit of restriction determines maps into a derived direct image.
Applied to a morphism of distinguished triangles, this fixes the third
component and hence proves naturality of the connecting map.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

section
variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

lemma unit_cancel (e : F ⊣ G) {A : C} {B : D} [IsIso (e.counit.app (F.obj A))]
    {f g : G.obj (F.obj A) ⟶ G.obj B} (h : e.unit.app A ≫ f = e.unit.app A ≫ g) : f = g := by
  have : IsIso (F.map (e.unit.app A)) := by
    erw [← isIso_comp_right_iff _ (e.counit.app (F.obj A)), e.left_triangle_components]
    exact IsIso.id _
  apply (e.homEquiv _ _).symm.injective
  rw [← cancel_epi (F.map (e.unit.app A))]
  simp only [Adjunction.homEquiv_counit,← Category.assoc,← Functor.map_comp,h]

end

variable {X : Scheme.{0}} (V : X.Opens)
  {K L : DerivedCategory.Plus X.Modules}

lemma unit_ext {f g : DerivedCategory.Plus.ι.obj ((returnOpen V).obj K) ⟶
        DerivedCategory.Plus.ι.obj ((returnOpen V).obj L)}
    (h : restrictUnit V K ≫ f = restrictUnit V K ≫ g) : f = g := by
  have := counit_iso V ((onOpen V).obj K)
  have u : (ObjectProperty.homMk f : (returnOpen V).obj K ⟶ (returnOpen V).obj L) =
      ObjectProperty.homMk g :=
    unit_cancel (adjunction V) (A:=K) (B:=(onOpen V).obj L) (ObjectProperty.hom_ext _ h)
  exact congrArg DerivedCategory.Plus.ι.map u

theorem boundary_natural (u : K ⟶ L) :
    localizationBoundary V K ≫ (DerivedCategory.Plus.ι.map
      ((supported V).rightDerivedFunctorPlus.map u))⟦(1 : ℤ)⟧' =
      DerivedCategory.Plus.ι.map ((returnOpen V).map u) ≫ localizationBoundary V L := by
  have a : along V K ≫ DerivedCategory.Plus.ι.map u =
      DerivedCategory.Plus.ι.map ((supported V).rightDerivedFunctorPlus.map u) ≫ along V L := by
    unfold along
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg DerivedCategory.Plus.ι.map ((fromSupport V).naturality u).symm
  obtain ⟨c,hc,hc'⟩ := complete_distinguished_triangle_morphism _ _
    (boundary_distinguished V (L:=K)) (boundary_distinguished V (L:=L)) _ _ a
  have h : c = DerivedCategory.Plus.ι.map ((returnOpen V).map u) := by
    apply unit_ext V
    exact hc.trans ((Functor.map_comp DerivedCategory.Plus.ι _ _).symm.trans
      ((congrArg DerivedCategory.Plus.ι.map ((towardsOpen V).naturality u)).trans
        (Functor.map_comp _ _ _)))
  exact hc'.trans (congrArg (· ≫ localizationBoundary V L) h)

end IsoComm.V23.Support
