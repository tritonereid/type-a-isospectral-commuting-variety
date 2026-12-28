import Proof.V24ClosedStalk
import Proof.V23Epi

/-! # Exactness of direct image of modules along a closed embedding -/

noncomputable section
namespace IsoComm.V23.Closed
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Ringed
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {R : Y.Sheaf RingCat.{0}}

variable {M N : SheafOfModules.{0} (pulled f R)}

lemma forget_epi {A B : SheafOfModules.{0} R} (a : A ⟶ B) [Epi a] :
    Epi (underMap a) := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 R.obj)
  let G := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let H := SheafOfModules.toSheaf.{0} R
  have : PreservesFiniteColimits (F ⋙ H) :=
    inferInstanceAs (PreservesFiniteColimits
      (PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf _ AddCommGrpCat.{0}))
  exact V19.Cech.Direct.epi_transfer F G H (asIso
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit) a

lemma stalk_epi {A B : SheafOfModules.{0} R} (a : A ⟶ B) [Epi a] (y : Y) :
    Epi ((atPoint R y).map a) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr
    ((Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr (forget_epi a)) y)

lemma push_natural_ab {A B : X.Presheaf Ab} (a : A ⟶ B) (x : X) :
    (Presheaf.stalkFunctor Ab (f x)).map ((Presheaf.pushforward Ab f).map a) ≫
        B.stalkPushforward Ab f x =
      A.stalkPushforward Ab f x ≫ (Presheaf.stalkFunctor Ab x).map a := by
  apply Presheaf.stalk_hom_ext
  intro U h
  rw [Presheaf.stalkFunctor_map_germ_assoc,Presheaf.stalkPushforward_germ,
    Presheaf.stalkPushforward_germ_assoc,Presheaf.stalkFunctor_map_germ]
  rfl

lemma push_natural (a : M ⟶ N) (x : X) :
    (atPoint R (f x)).map ((push f R).map a) ≫ (under N).presheaf.stalkPushforward Ab f x =
      (under M).presheaf.stalkPushforward Ab f x ≫ (atPoint (pulled f R) x).map a :=
  push_natural_ab f (underMap a).hom x

lemma push_epi (hf : Topology.IsClosedEmbedding f) (a : M ⟶ N) [Epi a] :
    Epi ((push f R).map a) := by
  apply (SheafOfModules.toSheaf R).epi_of_epi_map
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr
  intro y
  apply (AddCommGrpCat.epi_iff_surjective _).mp
  change Epi ((atPoint R y).map ((push f R).map a))
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hy
    have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab
      (f:=f) hf.isInducing (under M).presheaf x
    have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab
      (f:=f) hf.isInducing (under N).presheaf x
    have := stalk_epi a x
    rw [← epi_comp_iff_of_isIso _ ((under N).presheaf.stalkPushforward Ab f x),push_natural]
    infer_instance
  · exact (push_outside f hf N y hy).epi _

scoped instance right (R : Y.Sheaf RingCat.{0}) : (push f R).IsRightAdjoint :=
  (adjunction f R).isRightAdjoint

scoped instance additive (R : Y.Sheaf RingCat.{0}) : (push f R).Additive where
  map_add := by intros; rfl

theorem push_exact (hf : Topology.IsClosedEmbedding f) (R : Y.Sheaf RingCat.{0}) :
    PreservesFiniteColimits (push f R) := by
  have : (push f R).PreservesEpimorphisms := ⟨fun a _ => push_epi f hf a⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (push f R)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end IsoComm.V23.Closed
