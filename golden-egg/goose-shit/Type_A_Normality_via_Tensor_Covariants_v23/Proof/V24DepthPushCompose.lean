import Proof.V24DepthPushFlasque
import Proof.V24AdjChange
import Proof.V24IntegralDerivedAction

/-!
# Composing right derived functors through a class of resolutions

When the first functor carries injective objects to a coresolving
class for the second one, the composite comparison unit has the
universal property of the right derived functor. An ordinary square
with this property on both sides gives a natural derived isomorphism.
-/

noncomputable section
namespace IsoComm.V23.DepthPush
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry Scheme.Modules TopologicalSpace
open V19.Cech.Direct Support
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open Integral

variable {C D A B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} A] [Category.{0} B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives A]
    (F : C ⥤ D) (G : D ⥤ B) [F.Additive] [G.Additive]

abbrev derives :=
  (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
    (compositeUnit F G) (CochainComplex.Plus.quasiIso C)

theorem viaClass {P : D → Prop} (hp : Coresolving P G)
    (hf : ∀ I : C, Injective I → P (F.obj I)) : derives F G := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (F ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  rw [compositeUnit_app]
  have hi := hp.isIso_unit (F.mapCochainComplexPlus.obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) (fun i =>
      hf _ (K.obj.X i).property)
  dsimp
  infer_instance

theorem viaInjective (hf : ∀ I : C, Injective I → Injective (F.obj I)) : derives F G := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (F ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  rw [compositeUnit_app]
  have hi := Integral.unit_injective G (F.mapCochainComplexPlus.obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) (fun i =>
      hf _ (K.obj.X i).property)
  dsimp
  infer_instance

variable {F G} {P : C ⥤ A} {E : A ⥤ B} [P.Additive] [E.Additive]

def deriveSquare (e : P ⋙ E ≅ F ⋙ G) (h₁ : derives P E) (h₂ : derives F G) :
    P.rightDerivedFunctorPlus ⋙ E.rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  have := h₁
  have := h₂
  exact Functor.rightDerivedNatIso _ _ (compositeUnit P E) (compositeUnit F G)
    (CochainComplex.Plus.quasiIso C)
    (Functor.isoWhiskerRight (DerivedOpen.onComplexes e) _)

end IsoComm.V23.DepthPush
