import Proof.V19CxBalance
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Computing the bounded-below derived functor on a single object
-/

noncomputable section
namespace IsoComm.V19.Cech.Balance
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open scoped Classical
universe u v
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (R : Type) [CommRing R] [Linear R C]
variable {K L M N : CochainComplex C ℤ}


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {D : Type*} [Category* D] [Abelian D] [EnoughInjectives C]

def lifted {Y : C} (I : InjectiveResolution Y) : CochainComplex.Plus (InjectiveObject C) := by
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ I.cochainComplex inferInstance
  refine ⟨L,0,?_⟩
  rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  exact inferInstanceAs (I.cochainComplex.IsStrictlyGE 0)

abbrev onSingle (F : C ⥤ D) [F.Additive] (Y : C) : DerivedCategory D :=
  DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor C 0).obj Y))

def injectiveComparison (F : C ⥤ D) [F.Additive] {Y : C} (I : InjectiveResolution Y) :
    Q.obj ((F.mapHomologicalComplex _).obj I.cochainComplex) ≅ onSingle F Y := by
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj (lifted I)
  let e : DerivedCategory.Plus.Q.obj K ≅ (DerivedCategory.Plus.singleFunctor C 0).obj Y :=
    DerivedCategory.Plus.ι.preimageIso ((asIso (Q.map I.ι')).symm)
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by unfold K; infer_instance
  exact DerivedCategory.Plus.ι.mapIso ((asIso (F.rightDerivedFunctorPlusUnit.app K)) ≪≫
    F.rightDerivedFunctorPlus.mapIso e)

end IsoComm.V19.Cech.Balance

