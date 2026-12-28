import Proof.V24LocTransport

/-! # Localization for a complementary open immersion

The complex of sections with support is taken on the ambient scheme.
The inclusion and the unit of restriction are the two canonical maps.
An injective model gives a distinguished triangle on every bounded
below object, with no finiteness assumption on the scheme.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} (V : X.Opens)

abbrev along (L : DerivedCategory.Plus X.Modules) :=
  DerivedCategory.Plus.ι.map ((fromSupport V).app L)

abbrev restrictUnit (L : DerivedCategory.Plus X.Modules) :=
  DerivedCategory.Plus.ι.map ((towardsOpen V).app L)

lemma triangle_on_model (K : CochainComplex.Plus X.Modules)
    (hK : ∀ i, Injective (K.obj.X i)) :
    Completes (along V (DerivedCategory.Plus.Q.obj K))
      (restrictUnit V (DerivedCategory.Plus.Q.obj K)) := by
  have := inj_model (supported V) K hK
  have := open_iso V K hK
  refine complete_move (triangleOfSES_distinguished (supported_exact V K hK)) _ _
    (DerivedCategory.Plus.ι.mapIso (asIso ((supported V).rightDerivedFunctorPlusUnit.app K)))
    (Iso.refl _) (DerivedCategory.Plus.ι.mapIso (asIso
      ((Integral.compositeUnit (restrictFunctor V.ι) (pushforward V.ι)).app K))) ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg DerivedCategory.Plus.ι.map (fromSupport_app V K).symm |>.trans
      (CategoryTheory.Functor.map_comp _ _ _)
  · rw [Iso.refl_hom, Category.id_comp]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg DerivedCategory.Plus.ι.map (towardsOpen_app V K).symm)

theorem localization (L : DerivedCategory.Plus X.Modules) :
    Completes (along V L) (restrictUnit V L) := by
  obtain ⟨b,hb⟩ := L.property
  have : L.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff L b).mp hb
  obtain ⟨I,_,⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso L b
  let K := (InjectiveObject.ι X.Modules).mapCochainComplexPlus.obj I
  obtain ⟨d,hd⟩ := triangle_on_model V K (fun i => (I.obj.X i).property)
  refine complete_move hd _ _
    (DerivedCategory.Plus.ι.mapIso ((supported V).rightDerivedFunctorPlus.mapIso e))
    (DerivedCategory.Plus.ι.mapIso e)
    (DerivedCategory.Plus.ι.mapIso ((returnOpen V).mapIso e)) ?_ ?_
  · exact (CategoryTheory.Functor.map_comp DerivedCategory.Plus.ι _ _).symm.trans
      ((congrArg DerivedCategory.Plus.ι.map ((fromSupport V).naturality e.hom).symm).trans
        (CategoryTheory.Functor.map_comp _ _ _))
  · exact (CategoryTheory.Functor.map_comp DerivedCategory.Plus.ι _ _).symm.trans
      ((congrArg DerivedCategory.Plus.ι.map ((towardsOpen V).naturality e.hom).symm).trans
        (CategoryTheory.Functor.map_comp _ _ _))

end IsoComm.V23.Support
