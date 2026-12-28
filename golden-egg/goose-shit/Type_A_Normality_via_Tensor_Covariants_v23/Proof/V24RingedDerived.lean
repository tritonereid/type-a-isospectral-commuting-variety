import Proof.V24RingedAdjunction
import Proof.V24IntegralExact

/-!
# Cohomology after exact inverse image

An exact functor may be moved past a right derived functor on the output
side. The comparison below is natural in bounded-below derived objects.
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

section
variable {A B D : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Abelian A] [Abelian B] [Abelian D] [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

abbrev cohomology (C : Type 1) [Category.{0} C] [Abelian C] (a : ℤ) :
    DerivedCategory.Plus C ⥤ C := DerivedCategory.Plus.ι ⋙ homologyFunctor _ a

def exactCohomology (a : ℤ) :
    G.rightDerivedFunctorPlus ⋙ cohomology D a ≅ cohomology B a ⋙ G :=
  Functor.isoWhiskerRight (Integral.exactIso G).symm (homologyFunctor _ a) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι (Affine.derivedH G a)

def deriveComposite :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnit
    (Integral.compositeUnit F G) (CochainComplex.Plus.quasiIso A)

def deriveCohomology (a : ℤ) :
    (F ⋙ G).rightDerivedFunctorPlus ⋙ cohomology D a ≅
      F.rightDerivedFunctorPlus ⋙ cohomology B a ⋙ G :=
  Functor.isoWhiskerRight (deriveComposite F G) (cohomology D a) ≪≫
    Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (exactCohomology G a)

end

lemma underlying_zero_iff {Y : TopCat.{0}} {R : Y.Sheaf RingCat.{0}}
    (M : SheafOfModules.{0} R) : IsZero M ↔ IsZero (under M) := by
  let F := SheafOfModules.toSheaf.{0} R
  change IsZero M ↔ IsZero (F.obj M)
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← F.map_id, ← F.map_zero M M]
  exact ⟨congrArg F.map, fun h => F.map_injective h⟩

end IsoComm.V23.Ringed
