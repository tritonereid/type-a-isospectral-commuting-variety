import Proof.V24RingedCounit
import Proof.V24RingedIso
import Proof.V24UpperExact

/-!
# The module inverse image adjunction

The inverse image of modules is a left adjoint to the ordinary pushforward
for the canonical ring map. Consequently it also agrees with the abstract
module pullback along that map.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable (R : Y.Sheaf RingCat.{0})

def adjunction : inverse f R ⊣ push f R where
  unit := unitTransformation f R
  counit := counitTransformation f R
  left_triangle_components M := by
    apply (SheafOfModules.toSheaf (pulled f R)).map_injective
    exact (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).left_triangle_components
      (under M)
  right_triangle_components N := by
    apply (SheafOfModules.toSheaf R).map_injective
    exact (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f).right_triangle_components
      (under N)

instance : (inverse f R).IsLeftAdjoint := (adjunction f R).isLeftAdjoint

def pullbackIso :
    inverse f R ≅ SheafOfModules.pullback.{0} (ringMap f R) :=
  Adjunction.leftAdjointUniq (adjunction f R)
    (SheafOfModules.pullbackPushforwardAdjunction (ringMap f R))

lemma inverse_mono {M N : SheafOfModules.{0} R} (a : M ⟶ N) [Mono a] :
    Mono ((inverse f R).map a) := by
  apply (SheafOfModules.toSheaf (pulled f R)).mono_of_mono_map
  change Mono ((Upper.inverse f).map ((SheafOfModules.toSheaf R).map a))
  have := Functor.map_mono (SheafOfModules.toSheaf R) a
  exact Upper.inverse_mono f _

instance : (inverse f R).PreservesMonomorphisms := ⟨fun a _ => inverse_mono f R a⟩

instance : (inverse f R).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (inverse f R)
  exact Functor.additive_of_preservesBinaryBiproducts (inverse f R)

instance : PreservesFiniteLimits (inverse f R) := by
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (inverse f R)
  exact Functor.preservesFiniteLimits_of_preservesHomology (inverse f R)

theorem exact_inverse : PreservesFiniteLimits (inverse f R) ∧
    PreservesFiniteColimits (inverse f R) := ⟨inferInstance, inferInstance⟩

end IsoComm.V23.Ringed
