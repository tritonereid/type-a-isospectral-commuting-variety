import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Joint monicity from a finite identity decomposition

For a covariant additive functor write a monomorphism as the finite
sum of the test arrows followed by their inclusions. This gives
literal cancellation for the family of test arrows, including on
elements when the functor lands in modules.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
universe u v w u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (G : C ⥤ D) [G.Additive] {A B : C} (f : A ⟶ B)
  {ι : Type w} [Fintype ι] {T : ι → C}
  (p : ∀ i, B ⟶ T i) (j : ∀ i, T i ⟶ B) (hid : ∑ i, p i ≫ j i = 𝟙 B)

include hid

lemma sum_tests :
    ∑ i, G.map (f ≫ p i) ≫ G.map (j i) = G.map f := by
  simp only [← Functor.map_comp, Category.assoc]
  rw [← G.map_sum, ← Preadditive.comp_sum,hid, Category.comp_id]

theorem joint_cancel (h : Mono (G.map f)) {W : D} (u v : W ⟶ G.obj A)
    (he : ∀ i, u ≫ G.map (f ≫ p i) = v ≫ G.map (f ≫ p i)) : u = v := by
  apply (cancel_mono (G.map f)).mp
  rw [← sum_tests G f p j hid, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc,he,Category.assoc]

theorem joint_zero (h : Mono (G.map f)) {W : D} (u : W ⟶ G.obj A)
    (he : ∀ i, u ≫ G.map (f ≫ p i) = 0) : u = 0 :=
  joint_cancel G f p j hid h u 0 (fun i => by rw [he,zero_comp])

section
variable {R : Type} [Ring R] (H : C ⥤ ModuleCat.{0} R) [H.Additive]

theorem elements (h : Mono (H.map f)) (x y : H.obj A)
    (he : ∀ i, H.map (f ≫ p i) x = H.map (f ≫ p i) y) : x = y := by
  apply (ModuleCat.mono_iff_injective _).mp h
  change (H.map f).hom x = (H.map f).hom y
  rw [← sum_tests H f p j hid, ModuleCat.hom_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (H.map (j i)) (he i)
end

end IsoComm.V23.TestPush
