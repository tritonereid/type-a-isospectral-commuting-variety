import Proof.V24ClosedDerived

/-!
# Fully faithful direct image from a closed ringed subspace

The pushforward along a closed embedding reflects isomorphisms by the
stalk formula. The ordinary counit is invertible by the unit calculation
on supported modules. The injective-resolution comparison then gives the
same assertion in the bounded-below derived category.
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
open TopCat Ringed

section
variable {X Y : TopCat.{0}} (f : X ⟶ Y) {R : Y.Sheaf RingCat.{0}}
    {M N : SheafOfModules.{0} (pulled f R)}

lemma reflect_push (hf : Topology.IsInducing f) (u : M ⟶ N) (h : IsIso ((push f R).map u)) :
    IsIso u := by
  suffices IsIso ((SheafOfModules.toSheaf (pulled f R)).map u) from
    isIso_of_reflects_iso _ (SheafOfModules.toSheaf (pulled f R))
  apply (Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Closed.Ab
    (f:=f) hf (under M).presheaf x
  have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Closed.Ab
    (f:=f) hf (under N).presheaf x
  change IsIso ((Closed.atPoint (pulled f R) x).map u)
  rw [← isIso_comp_left_iff ((under M).presheaf.stalkPushforward Closed.Ab f x),
    ← Closed.push_natural]
  infer_instance
end

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem counit_app (M : Modules i) : IsIso ((Closed.adj i).counit.app M) := by
  have : IsIso ((Closed.adj i).unit.app ((Closed.direct i).obj M)) :=
    Closed.unit_iso i.base i.isClosedEmbedding _ (Closed.push_outside i.base i.isClosedEmbedding M)
  apply reflect_push i.base i.isClosedEmbedding.isInducing
  change IsIso ((Closed.direct i).map ((Closed.adj i).counit.app M))
  rw [← isIso_comp_left_iff ((Closed.adj i).unit.app ((Closed.direct i).obj M)),
    Adjunction.right_triangle_components]
  infer_instance

theorem counit_iso : IsIso (Closed.adj i).counit := by
  have : ∀ M : Modules i, IsIso ((Closed.adj i).counit.app M) := counit_app i
  exact NatIso.isIso_of_isIso_app _

def cancelClosed : Closed.directD i ⋙ Closed.inverseD i ≅ 𝟭 _ := by
  have := counit_iso i
  have : ∀ M, IsIso ((Closed.adjD i).counit.app M) := DerivedOpen.counit_iso (Closed.adj i)
  have : IsIso (Closed.adjD i).counit := NatIso.isIso_of_isIso_app _
  exact asIso (Closed.adjD i).counit

end IsoComm.V23.DepthPush
