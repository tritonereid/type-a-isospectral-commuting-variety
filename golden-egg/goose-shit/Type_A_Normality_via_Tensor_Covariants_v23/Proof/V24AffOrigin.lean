import Proof.V24IntegralHeart
import Proof.V24IntegralLocus
import Proof.V23McKayRepresent

/-!
# Acyclicity on the heart for derived affine comparisons

The condition says that deriving the functor at a single object
gives its ordinary value in degree zero.
-/

noncomputable section
namespace IsoComm.V23.AffineDerived
open CategoryTheory CategoryTheory.Limits DerivedCategory
open Integral McKay
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 75000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

abbrev Acyclic [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (X : C) : Prop :=
  IsIso (F.rightDerivedFunctorPlusUnit.app (singlePlus X))

lemma exact_acyclic [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) : Acyclic F X :=
  have := exact_unit_iso F
  inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app (singlePlus X)))

def singleRead (F : C ⥤ D) [F.Additive] (X : C) :
    F.mapCochainComplexPlus.obj (singlePlus X) ≅ singlePlus (F.obj X) :=
  ObjectProperty.isoMk (CochainComplex.plus D)
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

lemma single_iso {F H : C ⥤ D} [F.Additive] [H.Additive] (t : F ⟶ H)
    (X : C) (h : IsIso (t.app X)) :
    IsIso (t.mapCochainComplexPlus.app (singlePlus X)) := by
  let a := t.mapCochainComplexPlus.app (singlePlus X)
  have : ∀ i, IsIso (a.hom.f i) := by
    intro i
    change IsIso (t.app ((single X).X i))
    by_cases hi : i = 0
    · subst i
      rw [NatTrans.isIso_app_iff_of_iso t (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X)]
      exact h
    · have hz := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi
      exact (F.map_isZero hz).isIso (H.map_isZero hz) _
  have : IsIso ((CochainComplex.plus D).ι.map a) :=
    HomologicalComplex.Hom.isIso_of_components a.hom
  exact isIso_of_reflects_iso a (CochainComplex.plus D).ι

def origin_iso [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (X : C) (h : Acyclic F X) :
    F.rightDerivedFunctorPlus.obj (origin X) ≅ origin (F.obj X) :=
  (asIso (F.rightDerivedFunctorPlusUnit.app (singlePlus X))).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (singleRead F X)

end IsoComm.V23.AffineDerived
