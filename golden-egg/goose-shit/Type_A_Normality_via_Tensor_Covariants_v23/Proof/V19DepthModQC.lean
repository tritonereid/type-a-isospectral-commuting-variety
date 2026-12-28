import Proof.V19DepthModDiagram

/-! # Quasi-coherence on an arbitrary affine open cover -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open SheafOfModules TopologicalSpace
set_option backward.defeqAttrib.useBackward true

variable (M : X.Modules) {a : Spec R ⟶ X} [IsOpenImmersion a]

def rangePres (p : (M.restrict a).Presentation) :
    (SheafOfModules.over M a.opensRange).Presentation := by
  let U := a.opensRange
  let b := IsOpenImmersion.lift a U.ι (by rw [U.range_ι]; exact Set.Subset.rfl)
  let e : restrictFunctor a ⋙ restrictFunctor b ≅ restrictFunctor U.ι :=
    (restrictFunctorComp b a).symm ≪≫ restrictFunctorCongr (IsOpenImmersion.lift_fac ..)
  let p' : (M.restrict U.ι).Presentation :=
    Presentation.ofIsIso (e.app M).hom (presentationRestrict b p)
  let d := overEquiv U
  let u : d.inverse.obj (M.restrict U.ι) ≅ SheafOfModules.over M U :=
    d.inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫ (d.unitIso.app _).symm
  exact Presentation.ofIsIso u.hom (p'.map d.inverse (d.unitIso.app _))

def chartPres {V : ModuleCat R} (e : tilde V ≅ M.restrict a) :
    (SheafOfModules.over M a.opensRange).Presentation :=
  rangePres M (Presentation.ofIsIso e.hom (presentationTilde V .univ (by simp) _
    (Submodule.span_eq _)))

theorem quasicoherent_of_charts
    (h : ∀ x : X, ∃ (R : CommRingCat.{0}) (a : Spec R ⟶ X) (_ : IsOpenImmersion a)
      (V : ModuleCat.{0} R), x ∈ Set.range a ∧ Nonempty (tilde V ≅ M.restrict a)) :
    M.IsQuasicoherent := by
  choose A f hf V hc e using h
  let D : QuasicoherentData.{0} M :=
    { I := X
      X := fun x => (f x).opensRange
      coversTop := by
        rw [Opens.coversTop_iff,IsOpenCover]
        apply top_unique
        intro x _
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hc x⟩
      presentation := fun x => chartPres M (e x).some }
  exact D.isQuasicoherent

theorem qc_atlas {d : ℕ} {C : Glued.Atlas d} (N : C.scheme.Modules)
    (h : ∀ I (hI : I.Nonempty), ∃ V : ModuleCat (C.B I),
      Nonempty (tilde V ≅ N.restrict (C.chartMap I hI))) :
    N.IsQuasicoherent := by
  apply quasicoherent_of_charts
  intro x
  obtain ⟨I,hI,hx⟩ := C.chart_cover x
  obtain ⟨V,e⟩ := h I hI
  exact ⟨_,C.chartMap I hI,inferInstance,V,hx,e⟩

end IsoComm.V19.Hilb.Affine
