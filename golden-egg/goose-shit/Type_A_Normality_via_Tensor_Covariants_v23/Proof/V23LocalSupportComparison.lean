import Proof.V23LocalSupportAcyclic

/-! # The comparison morphism on bounded below resolutions -/

noncomputable section
namespace IsoComm.V23.Support.Coresolving
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {P : C → Prop} {G : C ⥤ D} [G.Additive] (h : Coresolving P G)

private lemma left_quasiIso {S : ShortComplex (CochainComplex D ℤ)}
    (hs : S.ShortExact) (ha : S.X₃.Acyclic) : QuasiIso S.f := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap S.f i) :=
    (hs.homology_exact₁ (i-1) i (by simp)).mono_g ((ha (i-1)).isZero_homology.eq_of_src _ _)
  have : Epi (homologyMap S.f i) :=
    (hs.homology_exact₂ i).epi_f ((ha i).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

include h

theorem map_quasiIso {K L : CochainComplex C ℤ} (i : K ⟶ L) [Mono i] [QuasiIso i]
    (n : ℤ) [L.IsStrictlyGE n] (hk : ∀ a, P (K.X a)) (hl : ∀ a, P (L.X a)) :
    QuasiIso ((G.mapHomologicalComplex _).map i) := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have he (a : ℤ) := (shortExact_iff_degreewise_shortExact S).mp hs a
  have : S.X₃.IsStrictlyGE n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro a ha
    have : Epi (S.g.f a) := (he a).epi_g
    exact IsZero.of_epi (S.g.f a) (L.isZero_of_isStrictlyGE n a ha)
  have hc (a : ℤ) : P (S.X₃.X a) := h.quotient _ (he a) (hk a) (hl a)
  have hq : (S.map (G.mapHomologicalComplex _)).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun a => h.exact _ (he a) (hk a) (hl a)
  exact left_quasiIso hq (h.acyclic _ (hs.acyclic_X₃ (inferInstanceAs (QuasiIso i))) n hc)

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- A bounded below complex of members of the class computes the actual
right derived functor by termwise application. -/
theorem isIso_unit (K : CochainComplex.Plus C) (hk : ∀ a, P (K.obj.X a)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L,i,hi,hq,hI,hL⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective
    K.obj (n-1) n (by simp)
  let L' : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ L hI
  have hl : L'.IsStrictlyGE (n-1) := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hL
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L', n-1, hl⟩
  let j : K ⟶ J := ObjectProperty.homMk i
  have : IsIso (DerivedCategory.Plus.Q.map j) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hq
  have : IsIso (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map j)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso D) _
      (h.map_quasiIso i (n-1) hk (fun a => h.inj _ (hI a)))
  have : IsIso (G.rightDerivedFunctorPlusUnit.app J) := by unfold J; infer_instance
  have e := (G.rightDerivedFunctorPlusUnit.naturality j).symm
  simp only [Functor.comp_map] at e
  exact IsIso.of_isIso_fac_right e

end IsoComm.V23.Support.Coresolving
