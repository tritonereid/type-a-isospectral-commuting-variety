import Proof.V24RingedDerived
import Proof.V24ResAt
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Definition 4.4 over the inverse image ring

The support functor on a closed subscheme is obtained by applying inverse
image to the kernel of the restriction unit for the open complement. We
derive this composite itself. Its cohomology sheaves are naturally
isomorphic to the inverse images of the ambient support cohomology sheaves.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000

variable {Y W : Scheme.{0}} (i : W ⟶ Y)

/-- The ring on the underlying topological space of the closed subscheme. -/
abbrev ring := pulled i.base Y.ringCatSheaf

abbrev Modules := SheafOfModules.{0} (ring i)

/-- The module inverse image, independent of any choice of closed support. -/
abbrev pull : Y.Modules ⥤ Modules i := inverse i.base Y.ringCatSheaf

instance : (pull i).Additive :=
  inferInstanceAs (inverse i.base Y.ringCatSheaf).Additive

instance : PreservesFiniteLimits (pull i) :=
  inferInstanceAs (PreservesFiniteLimits (inverse i.base Y.ringCatSheaf))

instance : PreservesFiniteColimits (pull i) :=
  inferInstanceAs (PreservesFiniteColimits (inverse i.base Y.ringCatSheaf))

/-- Closed support with a specified open complement. -/
abbrev sectionsWithComplement (V : Y.Opens) : Y.Modules ⥤ Modules i :=
  Support.supported V ⋙ pull i

/-- Closed-support cohomology derived in the category of all modules. -/
abbrev cohomologyWithComplement (V : Y.Opens) (a : ℤ) :
    DerivedCategory.Plus Y.Modules ⥤ Modules i :=
  (sectionsWithComplement i V).rightDerivedFunctorPlus ⋙ cohomology (Modules i) a

def comparison (V : Y.Opens) (a : ℤ) :
    cohomologyWithComplement i V a ≅
      (Support.supported V).rightDerivedFunctorPlus ⋙ cohomology Y.Modules a ⋙ pull i :=
  deriveCohomology (Support.supported V) (pull i) a

variable [IsClosedImmersion i]

def complement : Y.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The functor denoted by H with closed support in Definition 4.4. -/
abbrev sections : Y.Modules ⥤ Modules i :=
  sectionsWithComplement i (complement i)

lemma sections_eq (M : Y.Modules) :
    (sections i).obj M =
      (pull i).obj (kernel (Support.toOpen (complement i) M)) := rfl

/-- Right derived functor of the kernel followed by module inverse image. -/
abbrev derived : DerivedCategory.Plus Y.Modules ⥤ DerivedCategory.Plus (Modules i) :=
  (sections i).rightDerivedFunctorPlus

/-- The cohomology sheaf in degree a over the inverse image structure sheaf. -/
abbrev localCohomology (a : ℤ) : DerivedCategory.Plus Y.Modules ⥤ Modules i :=
  derived i ⋙ cohomology (Modules i) a

def cohomologyIso (Z : DerivedCategory.Plus Y.Modules) (a : ℤ) :
    (localCohomology i a).obj Z ≅
      (pull i).obj (Support.supportedSheaf (complement i) Z a) :=
  (comparison i (complement i) a).app Z

def additiveComparison (Z : DerivedCategory.Plus Y.Modules) (a : ℤ) :
    under ((localCohomology i a).obj Z) ≅
      (Upper.inverse i.base).obj (Support.underlying (Support.supportedSheaf (complement i) Z a)) :=
  (SheafOfModules.toSheaf (ring i)).mapIso (cohomologyIso i Z a)

end IsoComm.V23.Ringed
