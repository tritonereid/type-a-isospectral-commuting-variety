import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Abelian

/-! # Forgetting the scalar action preserves sheaf epimorphisms -/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

theorem epi_transfer {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] (F : A ⥤ B) (G : B ⥤ A) (H : B ⥤ D)
    [F.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [PreservesFiniteColimits (F ⋙ H)]
    (e : G ⋙ F ≅ 𝟭 B) {X Y : B} (f : X ⟶ Y) [Epi f] : Epi (H.map f) := by
  let g := G.map f
  have a : F.map g ≫ (e.app Y).hom = (e.app X).hom ≫ f := e.hom.naturality f
  have hf : Epi (F.map g) := by
    have : F.map g = (e.app X).hom ≫ f ≫ (e.app Y).inv := by
      rw [← Category.assoc, ← a, Category.assoc,Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have h0 : F.map (cokernel.π g) = 0 := by
    rw [← cancel_epi (F.map g), ← F.map_comp, cokernel.condition, F.map_zero, comp_zero]
  let K := F ⋙ H
  have : Epi (K.map g) := by
    apply Preadditive.epi_of_cokernel_zero
    rw [← cancel_mono (cokernelComparison g K), π_comp_cokernelComparison, zero_comp]
    change H.map (F.map _) = 0
    rw [h0, H.map_zero]
  have : Epi (H.map (F.map g)) := this
  have h' := congrArg H.map a
  rw [Functor.map_comp,Functor.map_comp] at h'
  exact epi_of_epi_fac h'.symm

theorem forget_epi {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) [Epi φ] :
    Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 X.ringCatSheaf.obj)
  let G := SheafOfModules.forget.{0} X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars
    (𝟙 X.ringCatSheaf.obj)
  let H := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  have : PreservesFiniteColimits (F ⋙ H) :=
    inferInstanceAs (PreservesFiniteColimits
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj ⋙
        presheafToSheaf _ AddCommGrpCat.{0}))
  exact epi_transfer F G H (asIso
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit) φ

end IsoComm.V19.Cech.Direct
