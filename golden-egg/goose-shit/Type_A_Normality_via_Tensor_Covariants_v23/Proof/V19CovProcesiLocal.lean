import Proof.V19CovProcesiFree

/-!
# A local criterion for sheaf finite local freeness
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false




open SheafOfModules CategoryTheory.Limits
variable {X Y : Scheme.{0}} {R S : CommRingCat.{0}}


open TopologicalSpace
variable (M : X.Modules) (a : Spec R ⟶ X) [IsOpenImmersion a]

def trivialAt (x : X) : Prop :=
  ∃ (U : X.Opens), x ∈ U ∧ ∃ σ : (SheafOfModules.over M U).GeneratingSections,
    σ.IsFiniteType ∧ IsIso σ.π

theorem of_trivialAt (h : ∀ x, trivialAt M x) : M.IsFiniteType ∧ M.IsLocallyFree := by
  unfold trivialAt at h
  choose V hV σ hfin hiso using h
  have hc : (Opens.grothendieckTopology X).CoversTop V := by
    rw [Opens.coversTop_iff,IsOpenCover,eq_top_iff]
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hV x⟩
  let d : LocalGeneratorsData.{0} M := ⟨X,V,hc,σ⟩
  exact ⟨⟨d,⟨hfin⟩⟩,⟨d,⟨hiso⟩⟩⟩

variable [(M.restrict a).IsQuasicoherent]

def principalSections (r : R) :
    LocalizedModule.Away r (Sec a M) ≃ₗ[Localization.Away r] Sec (principal a r) M :=
  (LocalizedModule.equivTensorProduct (.powers r) (Sec a M)).trans
    ((tensorEquiv (restrictAdjunction (affineMap R (.of (Localization.Away r))))
        (M.restrict a)).trans (moduleSpecΓFunctor.mapIso (compareOpen M (a:=a)
          (b:=principal a r) (f:=CommRingCat.ofHom (algebraMap R (Localization.Away r)))
          rfl)).toLinearEquiv)

theorem trivialOfProjective [Module.Finite R (Sec a M)] [Module.Projective R (Sec a M)]
    (x : PrimeSpectrum R) : trivialAt M (a x) := by
  have := Module.finitePresentation_of_projective R (Sec a M)
  have hf : x ∈ Module.freeLocus R (Sec a M) := by rw [Module.freeLocus_eq_univ];trivial
  have : Module.Free _ _ := hf
  obtain ⟨r,hr,fr,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    x.asIdeal.primeCompl (LocalizedModule.mkLinearMap x.asIdeal.primeCompl (Sec a M))
    (Localization.AtPrime x.asIdeal)
  have hxr : a x ∈ (principal a r).opensRange := by
    obtain ⟨y,hy⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hr
    exact ⟨y,congrArg a hy⟩
  have : Module.Free (Localization.Away r) (Sec (principal a r) M) :=
    Module.Free.of_equiv (principalSections M a r)
  have : Module.Finite (Localization.Away r) (Sec (principal a r) M) :=
    Module.Finite.equiv (principalSections M a r)
  have : (M.restrict (principal a r)).IsQuasicoherent := by
    let f := affineMap R (.of (Localization.Away r))
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((restrictFunctorComp f a).app M).symm
      (Scheme.Modules.isQuasicoherent_restrictFunctor f (M.restrict a))
  exact ⟨_,hxr,free_sections M (principal a r)⟩

end IsoComm.V19.Hilb.Procesi
