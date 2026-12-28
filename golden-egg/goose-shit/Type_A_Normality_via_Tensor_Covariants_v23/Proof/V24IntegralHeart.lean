import Proof.V24IntegralDerivedMap
import Proof.V24IntegralExtend
import Proof.V23McKayBasic

/-!
# Checking the derived comparison on the heart

The input to the criterion is a calculation on ordinary nonnegative
injective resolutions. The result concerns the natural transformation
on the bounded-below derived category.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
open V19.Cech

variable {C D A B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} A] [Category.{0} B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives A]
    {F : C ⥤ D} {G : D ⥤ B} {P : C ⥤ A} {E : A ⥤ B}
    [F.Additive] [G.Additive] [P.Additive] [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (τ : P ⋙ E ⟶ F ⋙ G)

lemma derivedMap_origin {M : C} (I : InjectiveResolution M)
    (J : InjectiveResolution (F.obj M))
    (φ : (F.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex)
    [QuasiIso φ]
    (hq : QuasiIso ((τ.mapHomologicalComplex _).app I.cocomplex ≫
      (G.mapHomologicalComplex _).map φ)) :
    IsIso ((derivedMap τ).app (McKay.origin M)) := by
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj (Balance.lifted I)
  let L := (InjectiveObject.ι D).mapCochainComplexPlus.obj (Balance.lifted J)
  let e : DerivedCategory.Plus.Q.obj K ≅ McKay.origin M :=
    DerivedCategory.Plus.ι.preimageIso ((asIso (Q.map I.ι')).symm)
  let ψ : F.mapCochainComplexPlus.obj K ⟶ L :=
    ObjectProperty.homMk (extendTo (F:=F) (K:=I.cocomplex) φ)
  have hψ : QuasiIso ψ.hom := by
    change QuasiIso (extendTo (F:=F) (K:=I.cocomplex) φ)
    unfold extendTo
    infer_instance
  rw [NatTrans.isIso_app_iff_of_iso _ e.symm]
  apply derivedMap_iso τ K L ψ hψ
  exact extension_quasi τ (F:=F) (K:=I.cocomplex) (L:=J.cocomplex) φ hq


end IsoComm.V23.Integral

