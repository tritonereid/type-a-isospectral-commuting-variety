import Proof.V24HartogsIntersect

/-!
# Hartogs extension of regular functions on an affine normal scheme

An open containing every prime of height less than two contains the generic
point. Evaluation there produces a single rational function. The height-one
intersection theorem puts this fraction in the original coordinate ring.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {A : Type u} [CommRing A] [IsDomain A]
variable [IsNoetherianRing A] [IsIntegrallyClosed A]
local notation "Sec(" U ")" =>
  (Functor.obj (ObjectProperty.FullSubcategory.obj (structureSheafInType A A))) (op U)

/-- Restriction from the coordinate ring to the regular functions on the open. -/
theorem coordinates (U : Opens (PrimeSpectrum A))
    (hU : ∀ p : PrimeSpectrum A, p.asIdeal.height < 2 → p ∈ U) :
    Function.Bijective (algebraMap A Sec(U)) := by
  have hbot : (⊥ : PrimeSpectrum A) ∈ U := by
    apply hU
    change (⊥ : Ideal A).height < 2
    rw [Ideal.height_bot]
    exact zero_lt_two
  apply bijective_sections_of_regularOn hbot
  intro f hf
  refine (extend_fraction ?_ hf).exists
  intro P hp hP hp'
  apply hU
  change P.height < 2
  rw [hP]
  exact_mod_cast (show (1 : ℕ) < 2 by decide)

/-- Hartogs extension for the actual restriction map of the structure sheaf. -/
theorem affine (U : Opens (PrimeSpectrum A))
    (hU : ∀ p : PrimeSpectrum A, p.asIdeal.height < 2 → p ∈ U) :
    Function.Bijective ((Spec.structureSheaf A).obj.map
      (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  have h := coordinates U hU
  have ht : Function.Bijective (algebraMap A Sec(⊤)) :=
    StructureSheaf.algebraMap_obj_top_bijective
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := ht.surjective x
    obtain ⟨b, rfl⟩ := ht.surjective y
    exact congrArg (algebraMap A Sec(⊤)) (h.injective hxy)
  · intro s
    obtain ⟨a, ha⟩ := h.surjective s
    exact ⟨algebraMap A Sec(⊤) a, ha⟩

/-- Formulation in terms of the codimension of every point in the complement. -/
theorem affine_of_height (U : Opens (PrimeSpectrum A))
    (hU : ∀ p : PrimeSpectrum A, p ∉ U → 2 ≤ p.asIdeal.height) :
    Function.Bijective ((Spec.structureSheaf A).obj.map
      (homOfLE (show U ≤ ⊤ from le_top)).op) :=
  affine U fun p hp => by_contra fun hn => (hU p hn).not_gt hp

end IsoComm.V23.Hartogs
