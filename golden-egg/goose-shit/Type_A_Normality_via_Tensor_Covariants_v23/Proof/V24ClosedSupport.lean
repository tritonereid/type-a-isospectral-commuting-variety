import Proof.V24ClosedExact
import Proof.V24RingedSupport

/-! # Returning a sheaf supported on a closed subscheme to the ambient scheme -/

noncomputable section
namespace IsoComm.V23.Closed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Ringed DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 78000
variable {Y Z : Scheme.{0}} (i : Z ⟶ Y)

abbrev direct : Modules i ⥤ Y.Modules := push i.base Y.ringCatSheaf

instance : (direct i).Additive := additive i.base Y.ringCatSheaf

instance : PreservesFiniteLimits (direct i) :=
  inferInstanceAs (PreservesFiniteLimits (push i.base Y.ringCatSheaf))

def adj : Ringed.pull i ⊣ direct i := adjunction i.base Y.ringCatSheaf

variable [IsClosedImmersion i]
instance : PreservesFiniteColimits (direct i) := push_exact i.base i.isClosedEmbedding _

open Support TopCat
lemma sections_vanish (M : Y.Modules) (V : Y.Opens) (y : Y) (hy : y ∈ V) :
    IsZero ((atPoint Y.ringCatSheaf y).obj ((supported V).obj M)) := by
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  change Subsingleton (((supported V).obj M).presheaf.stalk y)
  apply subsingleton_of_forall_eq 0
  intro t
  have : Mono ((linearStalk y).map (incl V M)) := by
    have := Functor.preservesFiniteLimits_of_preservesHomology (linearStalk y)
    infer_instance
  apply (ModuleCat.mono_iff_injective ((linearStalk y).map (incl V M))).mp this
  obtain ⟨U,h,x,rfl⟩ := ((supported V).obj M).presheaf.exists_germ_eq t
  erw [stalk_germ, map_zero]
  let u : U ⊓ V ⟶ U := homOfLE inf_le_left
  rw [← M.presheaf.germ_res_apply u y ⟨h,hy⟩]
  have he : M.presheaf.map u.op ((incl V M).app U x) = 0 := incl_zero V M U x
  rw [he,map_zero]

theorem direct_iso (M : Y.Modules) :
    IsIso ((adj i).unit.app ((supported (complement i)).obj M)) :=
  unit_iso i.base i.isClosedEmbedding _ (fun y hy => sections_vanish M (complement i) y hy)

def supportedIso :
    supported (complement i) ≅ sections i ⋙ direct i :=
  NatIso.ofComponents (fun M => by
    have := direct_iso i M
    exact asIso ((adj i).unit.app ((supported (complement i)).obj M))) (by
      intro M N a
      exact (adj i).unit.naturality ((supported (complement i)).map a))

end IsoComm.V23.Closed
