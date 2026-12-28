import Proof.V19DepthModGenerators
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-! # A criterion for affine modules to be finite projective -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

abbrev locallyFiniteFree {A : Type} [CommRing A] (V : ModuleCat A) (r : A) : Prop :=
  Module.Finite (Localization.Away r) (LocalizedModule.Away r V) ∧
    Module.Free (Localization.Away r) (LocalizedModule.Away r V)

theorem finite_projective {A : Type} [CommRing A] (V : ModuleCat A)
    (h : ∀ p : PrimeSpectrum A, ∃ r ∉ p.asIdeal, locallyFiniteFree V r) :
    Module.Finite A V ∧ Module.Projective A V := by
  let s : Set A := {r | locallyFiniteFree V r}
  have hs : Ideal.span s = ⊤ := by
    by_contra hs
    obtain ⟨p,hp,hl⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨r,hr,hf⟩ := h ⟨p,inferInstance⟩
    exact hr (hl (Ideal.subset_span hf))
  have hp : Module.FinitePresentation A V := by
    apply Module.FinitePresentation.of_localizationSpan s hs
    rintro ⟨r,hr⟩
    have ⟨_,_⟩ := (show locallyFiniteFree V r from hr)
    exact Module.finitePresentation_of_projective (Localization.Away r) (LocalizedModule.Away r V)
  refine ⟨inferInstance,?_⟩
  rw [← Module.freeLocus_eq_univ_iff,Set.eq_univ_iff_forall]
  intro p
  obtain ⟨r,hr,hfin,hfr⟩ := h p
  exact (Module.basicOpen_subset_freeLocus_iff (M:=V) (f:=r)).mpr
    (by infer_instance) hr

variable (M : X.Modules) [M.IsQuasicoherent] (a : Spec R ⟶ X) [IsOpenImmersion a]

abbrev principal (a : Spec R ⟶ X) (r : R) : Spec (.of (Localization.Away r)) ⟶ X :=
  affineMap R (.of (Localization.Away r)) ≫ a

def principalEquiv (r : R) :
    LocalizedModule.Away r (Sec a M) ≃ₗ[Localization.Away r] Sec (principal a r) M :=
  (LocalizedModule.equivTensorProduct (.powers r) (Sec a M)).trans
    (openTensor M (a:=a) (b:=principal a r) rfl)

lemma finiteFree (r : R) [Module.Finite (Localization.Away r) (Sec (principal a r) M)]
    [Module.Free (Localization.Away r) (Sec (principal a r) M)] :
    locallyFiniteFree (Sec a M) r :=
  ⟨Module.Finite.equiv (principalEquiv M a r).symm,
    Module.Free.of_equiv (principalEquiv M a r).symm⟩

end IsoComm.V19.Hilb.Affine
