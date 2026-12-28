import Proof.V19CxBalanceQuasi
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Equality of the projective and injective constructions of derived Hom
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


def fromSingle (X : C) (I : CochainComplex C ℤ) :
    (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex _).obj I ≅
      linearHomComplex R ((CochainComplex.singleFunctor C 0).obj X) I :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    (Cochain.fromSingleLinearEquiv (R:=R) (X:=X) (K:=I) (zero_add n)).symm.toModuleIso)
      (by
        intro i j _
        ext z : 2
        exact Cochain.δ_fromSingleMk (K:=I) (X:=X) z (zero_add i) j j (zero_add j))

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

def balanced {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) :
    Q.obj ((P.complex.linearYonedaObj R Y).extend ComplexShape.embeddingUpNat) ≅
      Q.obj ((((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex _).obj
        I.cochainComplex) :=
  Q.mapIso (P.complex.extendLinearYonedaObjIso R Y) ≪≫
    (show Q.obj (linearHomComplex R P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y)) ≅
      Q.obj (linearHomComplex R P.cochainComplex I.cochainComplex) from
        asIso (Q.map (post R P.cochainComplex I.ι'))) ≪≫
    (asIso (Q.map (pre R I.cochainComplex P.π'))).symm ≪≫
    (Q.mapIso (fromSingle R X I.cochainComplex)).symm

end IsoComm.V19.Cech.Balance

