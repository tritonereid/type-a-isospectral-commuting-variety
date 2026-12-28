import Proof.V24LayerCompose

/-! # Transport of the injectivity test along iterated open immersions -/

noncomputable section
namespace IsoComm.V23.Restriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000

section
variable {C D : Type 1} [Category.{1} C] [Category.{1} D] (F : C ⥤ D)
    {A A' B B' : C}

theorem transport (e : A ≅ A') (u : B ≅ B')
    (h : Function.Injective (fun f : A' ⟶ B' => F.map f)) :
    Function.Injective (fun f : A ⟶ B => F.map f) := by
  intro f g he
  rw [← cancel_mono u.hom,← cancel_epi e.inv]
  apply h
  simp only [Functor.map_comp, show F.map f = F.map g from he]

end

variable {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (K : DerivedCategory.Plus Z.Modules)

def iterated : (res i).obj ((res j).obj K) ≅ (res (i ≫ j)).obj K :=
  DerivedCategory.Plus.ι.preimageIso
    (((Integral.exactIso (restrictFunctor i)).app ((res j).obj K)).symm ≪≫
      (restrictFunctor i).mapDerivedCategory.mapIso
        ((Integral.exactIso (restrictFunctor j)).app K).symm ≪≫
      (Functor.mapDerivedCategoryCompIso (restrictFunctor j) (restrictFunctor i)).app K.obj ≪≫
      (Integral.exactIso (restrictFunctor j ⋙ restrictFunctor i)).app K ≪≫
      DerivedCategory.Plus.ι.mapIso
        ((DerivedOpen.changeIso (restrictFunctorComp i j)).app K).symm)

def using_eq {u v : X ⟶ Z} [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) :
    (res u).obj K ≅ (res v).obj K := by
  subst v
  exact Iso.refl _

def successive {t : X ⟶ Z} [IsOpenImmersion t] (h : i ≫ j = t) :
    (res i).obj ((res j).obj K) ≅ (res t).obj K :=
  iterated i j K ≪≫ using_eq K h

end IsoComm.V23.Restriction
