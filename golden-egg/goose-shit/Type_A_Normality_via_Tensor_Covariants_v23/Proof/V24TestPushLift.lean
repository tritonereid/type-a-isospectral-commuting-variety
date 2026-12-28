import Proof.V24TestPushPoint
import Proof.V24LayerMain

/-!
# A Reynolds splitting in the bounded-below derived category

The fixed complex of the cube is bounded below. Full faithfulness of
the inclusion lifts the entire splitting, including the normalization,
to the category in which the layer obstruction is defined.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Stratum V19.Hilb V19.Hilb.Glued
open V19.Hilb.External V19.Hilb.Compare
open Layers Comparison
variable {n m r : ℕ}

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (G : C ⥤ D) [G.Full] [G.Faithful] [G.Additive]
    {X I : C} {H : Type*} [Group H] [Fintype H] {ρ : H → (X ⟶ X)}

def liftReynolds (d : Fixed.Reynolds (fun h => G.map (ρ h)) (G.obj I)) :
    Fixed.Reynolds ρ I where
  action := {
    one := G.map_injective (d.action.one.trans (G.map_id X).symm)
    mul := fun g h => G.map_injective ((d.action.mul g h).trans (G.map_comp _ _).symm) }
  incl := G.preimage d.incl
  proj := G.preimage d.proj
  weight := G.preimage d.weight
  split := by
    apply G.map_injective
    rw [G.map_comp,G.map_preimage,G.map_preimage,G.map_id,d.split]
  norm := by
    apply G.map_injective
    simp only [G.map_sum,G.map_preimage,G.map_id]
    exact d.norm
  avg := by
    apply G.map_injective
    simp only [G.map_comp,G.map_sum,G.map_preimage]
    exact d.avg
  avg' := by
    apply G.map_injective
    simp only [G.map_comp,G.map_sum,G.map_preimage]
    exact d.avg'

end

abbrev fixedPlus (n m : ℕ) := associatedPlus (A:=Sheaves.ring n m) (fixedCube n m).complex

def liftedReynolds (n m : ℕ) :
    Fixed.Reynolds (covS (m:=m) n) (fixedPlus n m) :=
  liftReynolds DerivedCategory.Plus.ι (ρ:=covS (m:=m) n) (I:=fixedPlus n m)
    (Sheaves.covariantFixed n m)


end IsoComm.V23.TestPush
