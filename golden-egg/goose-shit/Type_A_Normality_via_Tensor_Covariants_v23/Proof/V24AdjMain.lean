import Proof.V24AdjModel
import Proof.V24ResDerived

/-! # Derived adjunction and full faithfulness of a derived direct image -/

noncomputable section
namespace IsoComm.V23.DerivedOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory Integral
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 70000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D]
    {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive] (e : L ⊣ G)

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

omit [EnoughInjectives D] in
private lemma identity_on_models
    {F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    (τ : F ⟶ F)
    (h : ∀ K : CochainComplex.Plus C,
      (∀ i, Injective (K.obj.X i)) → τ.app (DerivedCategory.Plus.Q.obj K) = 𝟙 _)
    (X : DerivedCategory.Plus C) : τ.app X = 𝟙 _ := by
  obtain ⟨b,hb⟩ := X.property
  have : X.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff X b).mp hb
  obtain ⟨I,_,⟨v⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X b
  rw [← cancel_epi (F.map v.hom),τ.naturality,h _ (fun i => (I.obj.X i).property),
    Category.id_comp,Category.comp_id]

def adjunction : L.rightDerivedFunctorPlus ⊣ G.rightDerivedFunctorPlus where
  unit := unit e
  counit := counit e
  left_triangle_components := identity_on_models (F:=L.rightDerivedFunctorPlus)
    (Functor.whiskerRight (unit e) _ ≫ Functor.whiskerLeft _ (counit e))
    (fun K _ => left_model e K)
  right_triangle_components := identity_on_models (F:=G.rightDerivedFunctorPlus)
    (Functor.whiskerLeft _ (unit e) ≫ Functor.whiskerRight (counit e) _)
    (fun K hK => by
      have := Support.inj_model G K hK
      exact right_model e K)

lemma counit_iso [IsIso e.counit] (Y : DerivedCategory.Plus D) :
    IsIso ((adjunction e).counit.app Y) := by
  obtain ⟨b,hb⟩ := Y.property
  have : Y.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff Y b).mp hb
  obtain ⟨I,_,⟨v⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y b
  let K := (InjectiveObject.ι D).mapCochainComplexPlus.obj I
  have : IsIso ((compositeUnit G L).app K) := by
    have := exact_unit_iso L
    rw [compositeUnit_app]
    unfold K
    infer_instance
  have he : IsIso (e.counit.mapCochainComplexPlus.app K) := by
    let hv := asIso e.counit
    refine ⟨hv.inv.mapCochainComplexPlus.app K,?_,?_⟩
    · apply ObjectProperty.hom_ext
      ext i
      exact hv.hom_inv_id_app (K.obj.X i)
    · apply ObjectProperty.hom_ext
      ext i
      exact hv.inv_hom_id_app (K.obj.X i)
  have : IsIso ((counit e).app (DerivedCategory.Plus.Q.obj K)) := by
    rw [← isIso_comp_left_iff ((compositeUnit G L).app K),counit_app]
    infer_instance
  change IsIso ((counit e).app Y)
  rw [← isIso_comp_left_iff ((G.rightDerivedFunctorPlus ⋙ L.rightDerivedFunctorPlus).map v.hom),
    (counit e).naturality]
  infer_instance

end IsoComm.V23.DerivedOpen
