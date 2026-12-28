import Proof.V24Restricted
import Proof.V23GeometricInjective
import Proof.V23GeometricAffineWide
import Proof.V23LocalSupportTransfer
import Proof.V23Natural

/-! # Derived restriction for sections with support

Open restriction is exact and carries injectives to injectives. The calculation
on a bounded below injective resolution gives an isomorphism for any bounded
below object in the derived category of all sheaves of modules.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct TopologicalSpace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 105000

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive]

omit [EnoughInjectives D] in
lemma inj_model (K : CochainComplex.Plus C) (h : ∀ a, Injective (K.obj.X a)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject C) ℤ := HomologicalComplex.liftObjectProperty _ K.obj h
  obtain ⟨n,hn⟩ := K.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L,n,hL⟩)))


variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ C) (H : D ⥤ D) [G.Additive] [H.Additive]

abbrev total {A : Type 1} [Category.{0} A] [Abelian A] [EnoughInjectives A]
    (T : A ⥤ A) [T.Additive] (Z : DerivedCategory.Plus A) :=
  DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj Z)

theorem on_square (e : G ⋙ F ≅ F ⋙ H) (hf : ∀ I : C, Injective I → Injective (F.obj I))
    (Z : DerivedCategory.Plus C) :
    Nonempty (F.mapDerivedCategory.obj (total G Z) ≅
      total H (F.rightDerivedFunctorPlus.obj Z)) := by
  obtain ⟨b,hb⟩ := Z.property
  have : Z.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff Z b).mp hb
  obtain ⟨L,_,⟨u⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Z b
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  let P := F.mapCochainComplexPlus.obj K
  have hK : ∀ i, Injective (K.obj.X i) := fun i => (L.obj.X i).property
  have hP : ∀ i, Injective (P.obj.X i) := fun i => hf _ (hK i)
  have := inj_model F K hK
  have := inj_model G K hK
  have := inj_model H P hP
  let g : total G Z ≅ Q.obj ((G.mapHomologicalComplex _).obj K.obj) :=
    DerivedCategory.Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso u.symm ≪≫
      (asIso (G.rightDerivedFunctorPlusUnit.app K)).symm)
  let f : DerivedCategory.Plus.Q.obj P ≅ F.rightDerivedFunctorPlus.obj Z :=
    asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso u
  let h : Q.obj ((H.mapHomologicalComplex _).obj P.obj) ≅ total H (F.rightDerivedFunctorPlus.obj Z) :=
    DerivedCategory.Plus.ι.mapIso (asIso (H.rightDerivedFunctorPlusUnit.app P) ≪≫
      H.rightDerivedFunctorPlus.mapIso f)
  exact ⟨F.mapDerivedCategory.mapIso g ≪≫ F.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex e (.up ℤ)).app K.obj) ≪≫ h⟩

end

variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsOpenImmersion i] (V : X.Opens)
  (Z : DerivedCategory.Plus X.Modules) (a : ℤ)

abbrev supportedSheaf :=
  (homologyFunctor _ a).obj (total (supported V) Z)

theorem restriction :
    Nonempty ((restrictFunctor i).obj (supportedSheaf V Z a) ≅
      supportedSheaf (i ⁻¹ᵁ V) ((restrictFunctor i).rightDerivedFunctorPlus.obj Z) a) := by
  obtain ⟨e⟩ := on_square (restrictFunctor i) (supported V) (supported (i ⁻¹ᵁ V))
    (restrictSupport i V) (fun I _ => V19.Hilb.Geometric.inj_restrict i I) Z
  exact ⟨((Affine.derivedH (restrictFunctor i) a).app _).symm ≪≫
    (homologyFunctor _ a).mapIso e⟩

end IsoComm.V23.Support
