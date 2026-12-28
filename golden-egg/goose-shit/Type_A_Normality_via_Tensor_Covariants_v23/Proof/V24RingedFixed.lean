import Proof.V24RingedAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Compatibility of invariant objects with finite-limit-preserving functors

Fixed sections form the equalizer of the whole tuple of operators and the
diagonal. A comparison for this module equalizer will identify it with the
fixed abelian sheaf after forgetting the scalars.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section
variable {C : Type 1} [Category.{0} C] [HasEqualizers C]
  {M N B D : C} {p q : M ⟶ B} {r t : N ⟶ D}

def equivEqualizer (e : M ≅ N)
    (h : ∀ (Z : C) (z : Z ⟶ M), z ≫ p = z ≫ q ↔
      (z ≫ e.hom) ≫ r = (z ≫ e.hom) ≫ t) :
    equalizer p q ≅ equalizer r t where
  hom := equalizer.lift (equalizer.ι p q ≫ e.hom)
    ((h _ _).mp (equalizer.condition _ _))
  inv := equalizer.lift (equalizer.ι r t ≫ e.inv) ((h _ _).mpr (by
    rw [Category.assoc _ e.inv e.hom, e.inv_hom_id, Category.comp_id, equalizer.condition]))
  hom_inv_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc, equalizer.lift_ι, equalizer.lift_ι_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc, equalizer.lift_ι, equalizer.lift_ι_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [HasProducts.{0} C] [HasProducts.{0} D] [HasEqualizers C] [HasEqualizers D]
  {ι : Type} {M : C} {N : D} (u : ι → (M ⟶ M))

abbrev fixed := equalizer (Pi.lift u) (Pi.lift (fun _ : ι => 𝟙 M))

omit [HasEqualizers C] in
lemma invariant_iff {Z : C} (z : Z ⟶ M) :
    z ≫ Pi.lift u = z ≫ Pi.lift (fun _ : ι => 𝟙 M) ↔
      ∀ i, z ≫ u i = z := by
  constructor
  · intro h i
    simpa only [Category.assoc, Pi.lift_comp_π, Category.comp_id] using
      congrArg (· ≫ Pi.π (fun _ : ι => M) i) h
  · intro h
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, h, Category.comp_id]

variable [Finite ι] (F : C ⥤ D) [PreservesFiniteLimits F]

omit [HasEqualizers C] [HasEqualizers D] in
lemma mappedInvariant_iff {Z : D} (z : Z ⟶ F.obj M) :
    z ≫ F.map (Pi.lift u) = z ≫ F.map (Pi.lift (fun _ : ι => 𝟙 M)) ↔
      ∀ i, z ≫ F.map (u i) = z := by
  constructor
  · intro h i
    simpa only [Category.assoc, ← F.map_comp, Pi.lift_comp_π, F.map_id, Category.comp_id]
      using congrArg (· ≫ F.map (Pi.π (fun _ : ι => M) i)) h
  · intro h
    apply (cancel_mono (piComparison F (fun _ : ι => M))).mp
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, piComparison_comp_π, ← F.map_comp, Pi.lift_comp_π,
      F.map_id, Category.comp_id, h]

def fixedIso (v : ι → (N ⟶ N)) (e : F.obj M ≅ N)
    (he : ∀ i, F.map (u i) ≫ e.hom = e.hom ≫ v i) :
    F.obj (fixed u) ≅ fixed v := by
  refine PreservesEqualizer.iso F _ _ ≪≫ equivEqualizer e ?_
  intro Z z
  rw [mappedInvariant_iff, invariant_iff]
  apply forall_congr'
  intro i
  rw [Category.assoc, ← he, ← Category.assoc, cancel_mono]

end IsoComm.V23.Ringed
