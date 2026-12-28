import Proof.V19CovQuotLocal

/-!
# Descent of invariant maps on principal charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {n m : ℕ} {A : Type} [CommRing A]

abbrev principal (a : A) : Spec (.of (Localization.Away a)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))

instance principal_open (a : A) : IsOpenImmersion (principal a) :=
  IsOpenImmersion.of_isLocalization a

lemma principal_range (a : A) (x : PrimeSpectrum A) :
    x ∈ Set.range (principal a) ↔ x ∈ PrimeSpectrum.basicOpen a := by
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range _ a]
  rfl

variable (r : B n m)

abbrev localQuotient :
    Spec (.of (Localization.Away r.val)) ⟶ Spec (.of (Localization.Away r)) :=
  Spec.map (CommRingCat.ofHom (localInclusion r))

lemma local_square :
    IsPullback (principal r.val) (localQuotient r) (Glued.quotient n m) (principal r) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · rw [principal,principal,Glued.quotient,localQuotient,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
      (localInclusion_apply r x).symm))
  · ext x
    change Glued.quotient n m x ∈ Set.range (principal r) ↔ x ∈ Set.range (principal r.val)
    erw [principal_range,principal_range]
    rfl

abbrev onPrincipal (σ : Orderings m) :
    Spec (.of (Localization.Away r.val)) ⟶ Spec (.of (Localization.Away r.val)) :=
  Spec.map (CommRingCat.ofHom (localAction r σ))

@[reassoc] lemma action_chart (σ : Orderings m) :
    onPrincipal r σ ≫ principal r.val = principal r.val ≫ action n σ := by
  rw [onPrincipal,principal,action,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (localAction_apply r σ)))

lemma affine_descent (hr : r ≠ 0)
    (f : Spec (.of (Localization.Away r.val)) ⟶ Spec (.of A))
    (h : ∀ σ, onPrincipal r σ ≫ f = f) :
    ∃ g : Spec (.of (Localization.Away r)) ⟶ Spec (.of A), localQuotient r ≫ g = f := by
  obtain ⟨u,rfl⟩ := Spec.map_surjective f
  have e (σ : Orderings m) (x : A) : localAction r σ (u.hom x) = u.hom x := by
    have hσ := h σ
    rw [onPrincipal,← Spec.map_comp] at hσ
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hσ)) x
  obtain ⟨v,hv⟩ := local_factor r hr u.hom e
  refine ⟨Spec.map (CommRingCat.ofHom v),?_⟩
  rw [localQuotient,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hv)

lemma principal_descent {Y : Scheme.{0}} (hr : r ≠ 0)
    (f : Spec (.of (R n m)) ⟶ Y) (hf : ∀ σ, action n σ ≫ f = f)
    (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i]
    (hi : Set.range (principal r.val ≫ f) ⊆ Set.range i) :
    ∃ g, Descent.localCondition (Glued.quotient n m) f (principal r) g := by
  let F := IsOpenImmersion.lift i (principal r.val ≫ f) hi
  have hF : F ≫ i = principal r.val ≫ f := IsOpenImmersion.lift_fac _ _ _
  have he (σ : Orderings m) : onPrincipal r σ ≫ F = F := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hF,action_chart_assoc,hf]
  obtain ⟨g,hg⟩ := affine_descent r hr F he
  refine ⟨g ≫ i,?_⟩
  unfold Descent.localCondition
  apply (cancel_epi (local_square r).isoPullback.hom).mp
  rw [IsPullback.isoPullback_hom_fst_assoc,IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc (localQuotient r),hg,hF]

end IsoComm.V19.Hilb.Symmetric
