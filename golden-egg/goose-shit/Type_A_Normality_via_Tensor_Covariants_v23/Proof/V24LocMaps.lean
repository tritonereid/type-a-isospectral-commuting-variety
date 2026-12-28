import Proof.V24LocSES
import Proof.V24AdjMain

/-! # The two canonical morphisms in the localization triangle

They are defined on the entire bounded below derived category. The unit
is induced by the restriction adjunction and the canonical comparison for
a composite of right derived functors.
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

open Integral
variable {X : Scheme.{0}} (V : X.Opens)

abbrev returnOpen := (restrictFunctor V.ι).rightDerivedFunctorPlus ⋙
  (pushforward V.ι).rightDerivedFunctorPlus

def fromSupport : (supported V).rightDerivedFunctorPlus ⟶ 𝟭 _ :=
  Functor.rightDerivedDesc _ (supported V).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (inclusion V).mapCochainComplexPlus DerivedCategory.Plus.Q)

lemma fromSupport_app (K : CochainComplex.Plus X.Modules) :
    (supported V).rightDerivedFunctorPlusUnit.app K ≫
      (fromSupport V).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((inclusion V).mapCochainComplexPlus.app K) :=
  Functor.rightDerived_fac_app _ (supported V).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) (𝟭 _)
    (Functor.whiskerRight (inclusion V).mapCochainComplexPlus DerivedCategory.Plus.Q) K

def adjunction : (restrictFunctor V.ι).rightDerivedFunctorPlus ⊣
    (pushforward V.ι).rightDerivedFunctorPlus :=
  DerivedOpen.adjunction (restrictAdjunction V.ι)

lemma counit_iso (L : DerivedCategory.Plus V.toScheme.Modules) :
    IsIso ((adjunction V).counit.app L) :=
  DerivedOpen.counit_iso (restrictAdjunction V.ι) L

def towardsOpen : 𝟭 _ ⟶ returnOpen V := (adjunction V).unit

lemma towardsOpen_app (K : CochainComplex.Plus X.Modules) :
    (towardsOpen V).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((restrictAdjunction V.ι).unit.mapCochainComplexPlus.app K) ≫
        (compositeUnit (restrictFunctor V.ι) (pushforward V.ι)).app K :=
  DerivedOpen.unit_app (restrictAdjunction V.ι) K

lemma open_iso (K : CochainComplex.Plus X.Modules)
    (hK : ∀ i, Injective (K.obj.X i)) :
    IsIso ((compositeUnit (restrictFunctor V.ι) (pushforward V.ι)).app K) := by
  have := inj_model (restrictFunctor V.ι) K hK
  have := inj_model (pushforward V.ι) ((restrictFunctor V.ι).mapCochainComplexPlus.obj K)
    (fun i => by
      have := hK i
      exact V19.Hilb.Geometric.inj_restrict V.ι (K.obj.X i))
  rw [compositeUnit_app]
  infer_instance

end IsoComm.V23.Support
