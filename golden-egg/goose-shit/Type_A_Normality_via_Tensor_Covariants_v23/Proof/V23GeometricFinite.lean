import Proof.V23GeometricAffineWide
import Proof.V23SheafFinite
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Finite presentations on open subschemes

A finite presentation on a restricted sheaf is unchanged by further
open restriction. The corresponding module of sections on an affine
scheme is finite, by exactness and full faithfulness of tilde.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules IsoComm.V19.Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

def HasPresentation {X : Scheme.{0}} (M : X.Modules) : Prop :=
  ∃ p : M.Presentation, p.IsFinite

namespace HasPresentation
variable {X Y Z : Scheme.{0}} {M N : X.Modules} {R : CommRingCat.{0}}

lemma of_iso (e : M ≅ N) (h : HasPresentation M) : HasPresentation N := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.ofIsIso e.hom,inferInstance⟩

lemma restrict (a : Y ⟶ X) [IsOpenImmersion a] (h : HasPresentation M) :
    HasPresentation (M.restrict a) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨presentationRestrict a p,?_⟩
  constructor
  · exact ⟨show Finite p.generators.I from inferInstance⟩
  · exact ⟨show Finite p.relations.I from inferInstance⟩

lemma restrict_range {a : Y ⟶ X} [IsOpenImmersion a] {b : Z ⟶ X} [IsOpenImmersion b]
    (hb : Set.range b ⊆ Set.range a) (h : HasPresentation (M.restrict a)) :
    HasPresentation (M.restrict b) := by
  let j := IsOpenImmersion.lift a b hb
  exact of_iso (((restrictFunctorComp j a).symm ≪≫
    restrictFunctorCongr (IsOpenImmersion.lift_fac a b hb)).app M) (restrict j h)

lemma of_over (U : X.Opens) (p : (M.over U).Presentation) [p.IsFinite] :
    HasPresentation (M.restrict U.ι) := by
  let F := (overEquiv U).functor
  let q := p.map F (.refl _)
  have : q.IsFinite := by
    constructor
    · exact ⟨show Finite p.generators.I from inferInstance⟩
    · exact ⟨show Finite p.relations.I from inferInstance⟩
  exact ⟨q.ofIsIso ((overFunctorEquiv U).app M).hom,inferInstance⟩

lemma to_over (U : X.Opens) (h : HasPresentation (M.restrict U.ι)) :
    ∃ q : (M.over U).Presentation, q.IsFinite := by
  obtain ⟨p,hp⟩ := h
  let e := overEquiv U
  let q := p.map e.inverse (e.unitIso.app _)
  have : q.IsFinite := by
    constructor
    · exact ⟨show Finite p.generators.I from inferInstance⟩
    · exact ⟨show Finite p.relations.I from inferInstance⟩
  let c := e.inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫ (e.unitIso.app _).symm
  exact ⟨q.ofIsIso c.hom,inferInstance⟩

lemma on_cover {ι : Type} (U : ι → X.Opens) (hc : iSup U = ⊤)
    (h : ∀ i, HasPresentation (M.restrict (U i).ι)) : M.IsFinitePresentation := by
  choose p hp using fun i => to_over (U i) (h i)
  let D : M.QuasicoherentData :=
    ⟨ι,U,by rw [Opens.coversTop_iff,IsOpenCover]; exact hc,p⟩
  exact ⟨D,⟨hp⟩⟩

lemma of_tilde (L : ModuleCat.{0} R) [h : Module.FinitePresentation R L] :
    HasPresentation (tilde L) := by
  obtain ⟨s,hs,⟨t,ht⟩⟩ := h
  let p := presentationTilde L (s : Set L) hs (t : Set (↥s →₀ R)) ht
  exact ⟨p,⟨⟨show Finite ↥s from inferInstance⟩,⟨show Finite ↥t from inferInstance⟩⟩⟩

lemma of_affine [IsNoetherianRing R] {L : (Spec R).Modules} (h : affCoherent R L) :
    HasPresentation L := by
  have := h.1
  have := h.2
  have := Module.finitePresentation_of_finite R (sect L)
  exact of_iso (asIso L.fromTildeΓ) (of_tilde (sect L))

lemma finite {L : (Spec R).Modules} (h : HasPresentation L) : Module.Finite R (sect L) := by
  obtain ⟨p,hp⟩ := h
  let J := p.generators.I
  let F : (Spec R).Modules := SheafOfModules.free J
  let f : F ⟶ L := p.generators.π
  have : Epi f := inferInstanceAs (Epi p.generators.π)
  have : Finite J := inferInstanceAs (Finite p.generators.I)
  have hF : affCoherent R F := affCoherent.of_iso (tildeFinsupp J)
    (affCoherent.of_tilde (ModuleCat.of R (J →₀ R)))
  have := hF.1
  have := hF.2
  have := isIso_fromTildeΓ_of_presentation L p
  let g := moduleSpecΓFunctor.map f
  have hg : (tilde.functor R).map g = F.fromTildeΓ ≫ f ≫ inv L.fromTildeΓ := by
    rw [← cancel_mono L.fromTildeΓ,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    exact fromTildeΓNatTrans.naturality f
  have : Epi ((tilde.functor R).map g) := by rw [hg]; infer_instance
  have : Epi g := by
    constructor
    intro B k l e
    apply (tilde.functor R).map_injective
    rw [← cancel_epi ((tilde.functor R).map g),← Functor.map_comp,← Functor.map_comp,e]
  exact Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp inferInstance)

end HasPresentation
end IsoComm.V19.Hilb.Geometric
