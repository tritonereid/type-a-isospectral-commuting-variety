import Proof.V24ClosedSupport
import Proof.V24AdjChange
import Proof.V24LocActions

/-! # The derived support functor as direct image from the closed subspace -/

noncomputable section
namespace IsoComm.V23.Closed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Ringed DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 78000
variable {Y Z : Scheme.{0}} (i : Z ⟶ Y)

abbrev inverseD := (Ringed.pull i).rightDerivedFunctorPlus
abbrev directD := (direct i).rightDerivedFunctorPlus

def adjD : inverseD i ⊣ directD i := DerivedOpen.adjunction (adj i)

variable [IsClosedImmersion i]

def returnIso :
    (Support.supported (complement i)).rightDerivedFunctorPlus ≅ Ringed.derived i ⋙ directD i :=
  DerivedOpen.changeIso (supportedIso i) ≪≫ deriveComposite (sections i) (direct i)

def asDirect (L : DerivedCategory.Plus Y.Modules) :
    Support.total (Support.supported (complement i)) L ≅
      DerivedCategory.Plus.ι.obj ((directD i).obj ((Ringed.derived i).obj L)) :=
  DerivedCategory.Plus.ι.mapIso ((returnIso i).app L)

def first (L : DerivedCategory.Plus Y.Modules) :=
  (asDirect i L).inv ≫ Support.along (complement i) L

def last (L : DerivedCategory.Plus Y.Modules) :=
  Support.localizationBoundary (complement i) L ≫ (asDirect i L).hom⟦(1 : ℤ)⟧'

open CategoryTheory.Pretriangulated

theorem localization (L : DerivedCategory.Plus Y.Modules) :
    Triangle.mk (first i L) (Support.restrictUnit (complement i) L) (last i L) ∈ distTriang _ := by
  refine isomorphic_distinguished _ (Support.boundary_distinguished (complement i) (L:=L)) _
    (Triangle.isoMk
      (Triangle.mk (Support.along (complement i) L) (Support.restrictUnit (complement i) L)
        (Support.localizationBoundary (complement i) L))
      (Triangle.mk (first i L) (Support.restrictUnit (complement i) L) (last i L))
      (asDirect i L) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_).symm
  · exact (Category.comp_id _).trans ((asDirect i L).hom_inv_id_assoc _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

end IsoComm.V23.Closed
