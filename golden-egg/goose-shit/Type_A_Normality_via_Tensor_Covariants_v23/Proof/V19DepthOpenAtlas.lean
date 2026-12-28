import Mathlib.AlgebraicGeometry.Gluing

/-! # Principal transition diagrams indexed by nonempty intersections -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

/-- The coordinates used for the transition from S to T cut out
the common principal open of the charts indexed by T. -/
structure Atlas (d : ℕ) where
  B : Finset (Fin d) → CommRingCat.{0}
  step : ∀ {S T : Finset (Fin d)}, S ⊆ T → B S →+* B T
  refl : ∀ S, step (Finset.Subset.refl S) = RingHom.id _
  trans : ∀ {S T U : Finset (Fin d)} (h : S ⊆ T) (h' : T ⊆ U), (step h').comp (step h) = step (h.trans h')
  weight : ∀ S : Finset (Fin d), ↥S → Fin d → B S
  loc : ∀ {S T : Finset (Fin d)} (h : S ⊆ T) (i : ↥S),
    letI := (step h).toAlgebra
    IsLocalization.Away (∏ j ∈ T, weight S i j) (B T)

variable {d : ℕ}

abbrev Patch (d : ℕ) := {S : Finset (Fin d) // S.Nonempty}

namespace Atlas

variable (U : Atlas d) {S T V : Finset (Fin d)}

abbrev chart (S : Finset (Fin d)) := Spec (U.B S)

def incl (h : S ⊆ T) : U.chart T ⟶ U.chart S :=
  Spec.map (CommRingCat.ofHom (U.step h))

lemma incl_refl (S : Finset (Fin d)) : U.incl (Finset.Subset.refl S) = 𝟙 _ := by
  rw [incl,U.refl,CommRingCat.ofHom_id,Spec.map_id]

@[reassoc] lemma incl_comp (h : S ⊆ T) (h' : T ⊆ V) :
    U.incl h' ≫ U.incl h = U.incl (h.trans h') := by
  rw [incl,incl,incl,← Spec.map_comp,← CommRingCat.ofHom_comp,U.trans]

lemma incl_open (h : S ⊆ T) (i : ↥S) : IsOpenImmersion (U.incl h) := by
  let := (U.step h).toAlgebra
  have := U.loc h i
  exact IsOpenImmersion.of_isLocalization (S := U.B T) (∏ j ∈ T, U.weight S i j)

lemma in_incl (h : S ⊆ T) (i : ↥S) (p : PrimeSpectrum (U.B S)) :
    p ∈ Set.range (U.incl h) ↔ ∀ j ∈ T, U.weight S i j ∉ p.asIdeal := by
  let := (U.step h).toAlgebra
  have := U.loc h i
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (U.B S) (U.B T))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (U.B T) (∏ j ∈ T, U.weight S i j)]
  change (∏ j ∈ T, U.weight S i j) ∉ p.asIdeal ↔ _
  simp only [Ideal.IsPrime.prod_mem_iff,not_exists,not_and]

def diagram : (Patch d)ᵒᵖ ⥤ Scheme where
  obj S := U.chart S.unop.val
  map h := U.incl (leOfHom h.unop)
  map_id _ := U.incl_refl _
  map_comp _ _ := (U.incl_comp _ _).symm

instance {i j : (Patch d)ᵒᵖ} (f : i ⟶ j) : IsOpenImmersion (U.diagram.map f) :=
  U.incl_open (leOfHom f.unop) ⟨j.unop.property.choose,j.unop.property.choose_spec⟩

end Atlas
end IsoComm.V19.Hilb.Glued
