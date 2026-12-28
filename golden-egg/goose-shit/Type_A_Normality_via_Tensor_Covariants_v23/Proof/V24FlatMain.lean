import Proof.V24FlatRealize

/-! # Flat pullback is exact on all sheaves of modules

For an injective module over the stalk at a point, direct image of the associated
skyscraper along a flat morphism is injective. Extend maps to these sheaves
across a monomorphism by adjunction and check equality on every germ.
-/

noncomputable section
namespace IsoComm.V23.FlatPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Scheme.Modules IsoComm.V23.Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 72000
variable {X Y : Scheme.{0}} {M L : X.Modules} {U V : X.Opens} (x : X)
variable (N : ModuleCat.{0} (X.presheaf.stalk x))
variable (p : X ⟶ Y) [Flat p]

theorem push_injective [Injective N] :
    Injective ((Scheme.Modules.pushforward p).obj (sky x N)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.stalkMap p x)
  have := (ModuleCat.extendRestrictScalarsAdj (p.stalkMap x).hom).map_injective N inferInstance
  exact (pushModel x N p).injective

variable {A B : Y.Modules} (a : A ⟶ B) [Mono a]

lemma extend [Injective N] (c : (Scheme.Modules.pullback p).obj A ⟶ sky x N) :
    ∃ d : (Scheme.Modules.pullback p).obj B ⟶ sky x N, (Scheme.Modules.pullback p).map a ≫ d = c := by
  let adj := pullbackPushforwardAdjunction p
  have := push_injective x N p
  obtain ⟨d,hd⟩ := Injective.factors ((adj.homEquiv _ _ ) c) a
  refine ⟨(adj.homEquiv _ _).symm d, ?_⟩
  rw [← adj.homEquiv_naturality_left_symm,hd,Equiv.symm_apply_apply]

lemma mono : Mono ((Scheme.Modules.pullback p).map a) where
  right_cancellation := by
    intro L u v e
    let P := (Scheme.Modules.pullback p).obj A
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    refine Presheaf.section_ext (C := Ab) (X := X.toTopCat) ⟨P.presheaf,P.isSheaf⟩ U _ _ ?_
    intro x hx
    let Q := (linearStalk x).obj P
    let D := skyModel x (Injective.under Q)
    let c : P ⟶ sky x (Injective.under Q) := D.realize (Injective.ι Q)
    obtain ⟨d,hd⟩ := extend x (Injective.under Q) p a c
    have hc : u ≫ c = v ≫ c := by rw [← hd, ← Category.assoc, e, Category.assoc]
    apply (ModuleCat.mono_iff_injective (Injective.ι Q)).mp inferInstance
    exact (D.realize_apply (Injective.ι Q) U hx (u.app U s)).symm.trans
      ((congrArg (fun j : L ⟶ sky x (Injective.under Q) => D.read U (j.app U s) ⟨hx⟩) hc).trans
        (D.realize_apply (Injective.ι Q) U hx (v.app U s)))

/-- Flat pullback preserves finite limits, and as a left adjoint it preserves colimits. -/
theorem exact : PreservesFiniteLimits (Scheme.Modules.pullback p) := by
  let F := Scheme.Modules.pullback p
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
  intro S hS
  have : Mono S.f := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp inferInstance S hS).1,
    mono p S.f⟩

end IsoComm.V23.FlatPull
