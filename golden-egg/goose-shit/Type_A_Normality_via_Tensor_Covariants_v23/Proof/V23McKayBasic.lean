import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The equivariant transform as derived Hom

A right A-action on the test object T gives an A-module of maps out of T.
The derived functor is taken in the category of A-modules itself, so the
action is present before passage to the derived category.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [Category.{0} C] [Abelian C] {A : Type} [Ring A]
  (T : C) (ρ : A →+* (End T)ᵐᵒᵖ)

abbrev homFunctor : C ⥤ ModuleCat.{0} A :=
  preadditiveCoyonedaObj T ⋙ ModuleCat.restrictScalars ρ

lemma action (Y : C) (a : A) (x : (homFunctor T ρ).obj Y) :
    (a • x : (homFunctor T ρ).obj Y) = (ρ a).unop.asHom ≫ (x : T ⟶ Y) := rfl

variable [EnoughInjectives C]

abbrev transform : DerivedCategory.Plus C ⥤ DerivedCategory (ModuleCat.{0} A) :=
  (homFunctor T ρ).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

theorem transform_triangulated : (transform T ρ).IsTriangulated := inferInstance

abbrev origin : DerivedCategory.Plus C :=
  (DerivedCategory.Plus.singleFunctor C 0).obj T

abbrev regular (A : Type) [Ring A] : DerivedCategory (ModuleCat.{0} A) :=
  (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A)

/-- Bounded objects of the derived category whose cohomology modules are
finitely generated. For the noetherian skew group ring these are exactly
the bounded complexes with equivariant coherent cohomology. -/
def finiteBounded (A : Type) [Ring A] :
    ObjectProperty (DerivedCategory (ModuleCat.{0} A)) :=
  fun Y => (∃ l : ℤ, Y.IsGE l) ∧ (∃ h : ℤ, Y.IsLE h) ∧
    ∀ i : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).obj Y)

end IsoComm.V23.McKay
