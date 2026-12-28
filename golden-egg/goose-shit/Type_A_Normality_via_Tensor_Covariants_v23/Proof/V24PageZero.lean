import Proof.V24LocTriangle
import Proof.V24DepthPushLower
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Proof.V24PageSupport

/-! # Degree-zero supported cohomology injects naturally into the term stalk -/

noncomputable section
namespace IsoComm.V23.Page.Supports
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

variable {R : CommRingCat.{0}} {Y W : Scheme.{0}} (j : Y ⟶ Spec R) [IsOpenImmersion j]
  (i : W ⟶ Y) [IsClosedImmersion i] (w : W)

open Support DepthPush

abbrev restrictZero :=
  DerivedCategory.Plus.singleFunctor (Spec R).Modules 0 ⋙ (restrictFunctor j).rightDerivedFunctorPlus

abbrev pointOnOpen (y : Y) := linearStalk y ⋙ localScalars j y

def supportIso (a : ℤ) :
    M j i w a ≅ restrictZero j ⋙ (supported (Ringed.complement i)).rightDerivedFunctorPlus ⋙
      Ringed.cohomology Y.Modules a ⋙ pointOnOpen j (i w) :=
  Functor.isoWhiskerLeft (restrictZero j)
    (Functor.isoWhiskerRight (Ringed.localCohomologyStalk i w a) (localScalars j (i w)))

def readZero (y : Y) :
    restrictZero j ⋙ Ringed.cohomology Y.Modules 0 ⋙ pointOnOpen j y ≅
      Support.point (R:=R) (j y) :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (Spec R).Modules 0)
      (Ringed.exactCohomology (restrictFunctor j) 0)) (pointOnOpen j y) ≪≫
    Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso (Spec R).Modules 0)
      (restrictFunctor j ⋙ pointOnOpen j y) ≪≫ pointIso j y

lemma lower (N : (Spec R).Modules) : Lower ((restrictZero j).obj N) 0 := by
  have h : Lower ((DerivedCategory.Plus.singleFunctor _ 0).obj N) 0 :=
    fun a ha => isZero_of_isGE ((singleFunctor _ 0).obj N) 0 a ha
  exact h.derived (restrictFunctor j)

lemma negative (N : (Spec R).Modules) {b : ℤ} (h : b < 0) :
    IsZero ((M j i w b).obj N) :=
  ((pointOnOpen j (i w)).map_isZero
    (((lower j N).derived (supported (Ringed.complement i))) b h)).of_iso
      ((supportIso j i w b).app N)

variable (V : Y.Opens)

def includeZero :
    (supported V).rightDerivedFunctorPlus ⋙ Ringed.cohomology Y.Modules 0 ⟶
      Ringed.cohomology Y.Modules 0 :=
  Functor.whiskerRight (fromSupport V) (Ringed.cohomology Y.Modules 0)

lemma includeZero_mono (Z : DerivedCategory.Plus Y.Modules) (h : Lower Z 0) :
    Mono ((includeZero V).app Z) := by
  obtain ⟨d,hd⟩ := localization V Z
  have h' : Lower ((returnOpen V).obj Z) 0 :=
    (h.derived (restrictFunctor V.ι)).derived (pushforward V.ι)
  exact (HomologySequence.mono_homologyMap_mor₁_iff _ hd (-1) 0 (by omega)).mpr
    ((h' (-1) (by omega)).eq_of_src _ _)

/-- The injection of the row-zero group induced by the support counit. -/
def inclusion : M j i w 0 ⟶ Support.point (R:=R) (j (i w)) :=
  (supportIso j i w 0).hom ≫
    Functor.whiskerLeft (restrictZero j)
      (Functor.whiskerRight (includeZero (Ringed.complement i)) (pointOnOpen j (i w))) ≫
    (readZero j (i w)).hom

instance inclusion_mono (N : (Spec R).Modules) : Mono ((inclusion j i w).app N) := by
  have : PreservesFiniteLimits (linearStalk (i w)) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  have := includeZero_mono (Ringed.complement i) _ (lower j N)
  change Mono ((supportIso j i w 0).hom.app N ≫
    (pointOnOpen j (i w)).map ((includeZero (Ringed.complement i)).app ((restrictZero j).obj N)) ≫
    (readZero j (i w)).hom.app N)
  infer_instance

end IsoComm.V23.Page.Supports
