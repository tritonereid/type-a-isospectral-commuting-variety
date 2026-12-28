import Proof.V24DepthPushOnSupport
import Proof.V24DepthPushPart

/-!
# The derived support square before taking cohomology

For an arbitrary locally closed stratum the direct image on its
underlying space, with scalars over the inverse image ring, commutes
with the local cohomology functor. We state the comparison for all
bounded-below complexes and specialize the lower bound afterwards.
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

variable {X Y T : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (i : T ⟶ U.toScheme)
    [IsClosedImmersion i]

abbrev between : Ringed.Modules (into f U i) ⥤ Ringed.Modules i :=
  onModules (pullback.condition (f:=projection f U) (g:=i))

abbrev part {Y : Scheme.{0}} (V : Y.Opens) {T : Scheme.{0}}
    (k : T ⟶ V.toScheme) [IsClosedImmersion k] :=
  (restrictFunctor V.ι).rightDerivedFunctorPlus ⋙ Ringed.derived k

variable [NoetherianSpace X] [NoetherianSpace Y]

def changePart :
    part (lifted f U) (into f U i) ⋙ (between f U i).rightDerivedFunctorPlus ≅
    (pushforward f).rightDerivedFunctorPlus ⋙ part U i := by
  have := noetherian_open U
  have := noetherian_open (lifted f U)
  exact Functor.isoWhiskerLeft (restrictFunctor (lifted f U).ι).rightDerivedFunctorPlus
      (onSupport (pullback.condition (f:=projection f U) (g:=i)) (complement f U i)) ≪≫
    Functor.isoWhiskerRight (restrictPushDerived f U).symm (Ringed.derived i)

theorem boundPart (L : DerivedCategory.Plus X.Modules) (r : ℤ)
    (h : Lower ((part (lifted f U) (into f U i)).obj L) r) :
    Lower ((part U i).obj ((pushforward f).rightDerivedFunctorPlus.obj L)) r :=
  (h.derived (between f U i)).of_iso ((changePart f U i).app L).symm

end IsoComm.V23.DepthPush
