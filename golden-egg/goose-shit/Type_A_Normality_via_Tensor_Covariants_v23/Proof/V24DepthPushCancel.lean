import Proof.V24DepthPushCounit
import Proof.V24DepthPushCompose

/-!
# Cancelling a closed direct image from a natural isomorphism

We also verify the acyclicity condition needed to derive a composite
starting with the direct image from the ringed subspace.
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

variable {X Z : Scheme.{0}} (i : Z ⟶ X)

theorem starting_direct {B : Type 1} [Category.{0} B] [Abelian B]
    (G : X.Modules ⥤ B) [G.Additive] : derives (Closed.direct i) G :=
  viaInjective _ _ (fun M h => (Closed.adj i).map_injective M h)

universe v u
variable [IsClosedImmersion i]
    {A : Type u} [Category.{v} A] (F G : A ⥤ DerivedCategory.Plus (Ringed.Modules i))

def cancelDirect (e : F ⋙ Closed.directD i ≅ G ⋙ Closed.directD i) : F ≅ G :=
  Functor.isoWhiskerLeft F (cancelClosed i).symm ≪≫
    Functor.isoWhiskerRight e (Closed.inverseD i) ≪≫
      Functor.isoWhiskerLeft G (cancelClosed i)

end IsoComm.V23.DepthPush
