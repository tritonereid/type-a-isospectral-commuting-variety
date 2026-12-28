import Proof.V19CxBalancePlus
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Naturality of the comparison with the bounded-below right derived functor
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
  {Y Z : C} {I : InjectiveResolution Y} {J : InjectiveResolution Z} {f : Y ⟶ Z}

abbrev liftDiagram {Y : C} (I : InjectiveResolution Y) : CochainComplex.Plus C :=
  (InjectiveObject.ι C).mapCochainComplexPlus.obj (lifted I)

def invI {Y : C} (I : InjectiveResolution Y) :
    DerivedCategory.Plus.Q.obj (liftDiagram I) ≅ (DerivedCategory.Plus.singleFunctor C 0).obj Y :=
  DerivedCategory.Plus.ι.preimageIso ((asIso (Q.map I.ι')).symm)

abbrev liftMap (φ : InjectiveResolution.Hom I J f) : liftDiagram I ⟶ liftDiagram J :=
  ObjectProperty.homMk φ.hom'

omit [EnoughInjectives C] in
lemma invI_natural (φ : InjectiveResolution.Hom I J f) :
    CommSq (DerivedCategory.Plus.Q.map (liftMap φ)) (invI I).hom (invI J).hom
      ((DerivedCategory.Plus.singleFunctor C 0).map f) := by
  constructor
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp,invI,Functor.preimageIso,Functor.map_preimage]
  exact (CommSq.vert_inv (g:=asIso (Q.map I.ι')) (h:=asIso (Q.map J.ι'))
    (Q.map_commSq (CommSq.mk φ.ι'_comp_hom'.symm))).w

abbrev singleMap (F : C ⥤ D) [F.Additive] (f : Y ⟶ Z) : onSingle F Y ⟶ onSingle F Z :=
  DerivedCategory.Plus.ι.map
    (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f))

theorem injective_natural (F : C ⥤ D) [F.Additive] (φ : InjectiveResolution.Hom I J f) :
    CommSq (Q.map ((F.mapHomologicalComplex _).map φ.hom')) (injectiveComparison F I).hom
      (injectiveComparison F J).hom (singleMap F f) := by
  have a := CommSq.mk (F.rightDerivedFunctorPlusUnit.naturality (liftMap φ))
  have b := F.rightDerivedFunctorPlus.map_commSq (invI_natural φ)
  have c := DerivedCategory.Plus.ι.map_commSq (a.vert_comp b)
  exact c

end IsoComm.V19.Cech.Balance

