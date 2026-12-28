import Proof.V24UpperInverse
import Mathlib.Algebra.Category.Grp.EpiMono

/-! # The sheaf of simultaneous fixed sections

It is the equalizer of the tuple of endomorphisms and the diagonal.
Its vanishing can be checked on fixed elements of the ambient stalks.
-/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000

variable {ι : Type} {M N : AddCommGrpCat.{0}}

def Fixed (u : ι → (M ⟶ M)) :=
  {z : M // ∀ i, u i z = z}

lemma fixed_iso (e : M ≅ N) {u : ι → (M ⟶ M)} {v : ι → (N ⟶ N)}
    (he : ∀ i, u i ≫ e.hom = e.hom ≫ v i) (h : Subsingleton (Fixed u)) :
    Subsingleton (Fixed v) := by
  have hi (i : ι) : e.inv ≫ u i = v i ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,he,← Category.assoc,e.inv_hom_id,Category.id_comp,
      Category.assoc,e.inv_hom_id,Category.comp_id]
  have hf (z : Fixed v) (i : ι) : u i (e.inv z.val) = e.inv z.val := by
    rw [← ConcreteCategory.comp_apply,hi,ConcreteCategory.comp_apply,z.property]
  refine ⟨fun x y => Subtype.ext ((ConcreteCategory.bijective_of_isIso e.inv).1 ?_)⟩
  exact congrArg (fun z : Fixed u => z.val) (h.elim ⟨_,hf x⟩ ⟨_,hf y⟩)

variable {X : TopCat.{0}} {F : AbSheaf X} (u : ι → (F ⟶ F))

def tuple : F ⟶ ∏ᶜ fun _ : ι => F :=
  Pi.lift u

def diagonal (ι : Type) (F : AbSheaf X) : F ⟶ ∏ᶜ fun _ : ι => F :=
  Pi.lift (fun _ => 𝟙 F)

abbrev fixedSheaf : AbSheaf X := equalizer (tuple u) (diagonal ι F)

abbrev fixedInclusion : fixedSheaf u ⟶ F := equalizer.ι (tuple u) (diagonal ι F)

lemma fixedInclusion_comp (i : ι) : fixedInclusion u ≫ u i = fixedInclusion u := by
  have h := congrArg (· ≫ Pi.π (fun _ : ι => F) i)
    (equalizer.condition (tuple u) (diagonal ι F))
  simp only [Category.assoc,tuple,diagonal,Pi.lift_comp_π,Category.comp_id] at h
  exact h

lemma fixed_isZero (h : ∀ x : X, Subsingleton (Fixed (fun i => (stalk x).map (u i)))) :
    IsZero (fixedSheaf u) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  apply (AddCommGrpCat.isZero_iff_subsingleton).mpr
  have hf (z : (stalk x).obj (fixedSheaf u)) (i : ι) :
      (stalk x).map (u i) ((stalk x).map (fixedInclusion u) z) =
        (stalk x).map (fixedInclusion u) z := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,fixedInclusion_comp]
  have hm : Mono ((stalk x).map (fixedInclusion u)) := inferInstance
  refine ⟨fun z w => (AddCommGrpCat.mono_iff_injective _).mp hm ?_⟩
  exact congrArg (fun y : Fixed (fun i => (stalk x).map (u i)) => y.val)
    ((h x).elim ⟨_,hf z⟩ ⟨_,hf w⟩)

end IsoComm.V23.Upper
