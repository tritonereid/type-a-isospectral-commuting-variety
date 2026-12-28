import Proof.V23GeometricFinite
import Proof.V23GeometricWide

/-!
# Equivalence of chartwise coherence with finite presentation

Finite type and quasi-coherence imply finite generation of sections
on every affine open. Conversely, a finite presentation on each
member of an affine atlas gives an actual finite presentation in the
sense of sheaves of modules.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules IsoComm.V19.Hilb.Affine Glued Smooth External Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem affine_finite {X : Scheme.{0}} {R : CommRingCat.{0}}
    (M : X.Modules) [M.IsQuasicoherent] [hfin : M.IsFiniteType]
    (a : Spec R ⟶ X) [IsOpenImmersion a] : Module.Finite R (Sec a M) := by
  let s : Set R := {r | Module.Finite (Localization.Away r) (LocalizedModule.Away r (Sec a M))}
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨p,hp,hl⟩ := Ideal.exists_le_maximal _ h
    let y : PrimeSpectrum R := ⟨p,inferInstance⟩
    obtain ⟨σ,hσ⟩ := hfin.exists_localGeneratorsData
    obtain ⟨i,hi⟩ := cover_mem σ (a y)
    obtain ⟨r,hr,h⟩ := subchart a y (σ.X i) hi
    have := hσ.isFiniteType i
    have := Generators.finite (σ.generators i) (a:=principal a r) h
    have hmem : r ∈ s := Module.Finite.equiv (principalEquiv M a r).symm
    exact hr (hl (Ideal.subset_span hmem))
  exact Module.Finite.of_localizationSpan s hs (fun r => r.property)

theorem finite_on_atlas {d : ℕ} {C : Atlas d} (M : C.scheme.Modules)
    (h : ∀ S hS, HasPresentation (M.restrict (C.chartMap S hS))) :
    M.IsFinitePresentation := by
  let U (i : Patch d) := (C.chartMap i.val i.property).opensRange
  apply HasPresentation.on_cover U
  · apply top_unique
    intro x _
    obtain ⟨S,hS,hx⟩ := C.chart_cover x
    exact Opens.mem_iSup.mpr ⟨⟨S,hS⟩,hx⟩
  · intro i
    exact HasPresentation.restrict_range (by rw [(U i).range_ι]; exact Set.Subset.rfl)
      (h i.val i.property)

variable {n m : ℕ} {M : (Glued.base n m).Modules}

theorem coherent_iff_isFinitePresentation :
    coherent n m M ↔ M.IsFinitePresentation := by
  constructor
  · intro h
    apply finite_on_atlas (C:=bAtlas n m)
    intro S hS
    have := Smooth.finite_type (⟨hS.choose,hS.choose_spec⟩ : ↥S)
    have : IsNoetherianRing (A S) := Algebra.FiniteType.isNoetherianRing ℂ (A S)
    exact HasPresentation.of_affine (R:=CommRingCat.of (A S)) (coherent_iff.mp h S hS)
  · intro h
    exact ⟨inferInstance,fun S hS => affine_finite M (baseMap S hS)⟩

theorem coherent_eq (n m : ℕ) :
    coherent n m = fun M : (Glued.base n m).Modules => M.IsFinitePresentation :=
  funext fun _ => propext coherent_iff_isFinitePresentation

theorem dual_finitely_presented (n m : ℕ) : (dualBundle n m).IsFinitePresentation :=
  coherent_iff_isFinitePresentation.mp (dual_coherent n m)

end IsoComm.V19.Hilb.Geometric
