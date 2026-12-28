import Proof.V19DepthOpenPB
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Smoothness and finite flatness for the glued schemes -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

open Hilb.Smooth
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ}

lemma scalar_smooth (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    AlgebraicGeometry.Smooth (scalar S) := by
  apply (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (smooth_base S hS)

theorem smooth (n m : ℕ) : AlgebraicGeometry.Smooth (structureMap n m) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth) (baseCover n m)
  intro i
  let j : Patch (count n m) := Opposite.unop i
  change AlgebraicGeometry.Smooth (baseMap j.val j.property ≫ structureMap n m)
  rw [baseMap_structureMap]
  exact scalar_smooth j.val j.property

lemma forget_finite (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsFinite (forgetOrder S) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (Procesi.finite hS)

lemma forget_flat (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Flat (forgetOrder S) := by
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (Procesi.flat hS)

theorem of_charts (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (h : ∀ (S : Finset (Fin (count n m))), S.Nonempty → P (forgetOrder S)) :
    P (pr₁ n m) := by
  apply IsZariskiLocalAtTarget.of_openCover (baseCover n m)
  intro i
  let j : Patch (count n m) := Opposite.unop i
  change P (pullback.snd (pr₁ n m) (baseMap j.val j.property))
  let c := (cartesian j.val j.property).flip
  rw [← c.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
  exact h j.val j.property

theorem finite (n m : ℕ) : IsFinite (pr₁ n m) :=
  of_charts (@IsFinite) forget_finite

theorem flat (n m : ℕ) : Flat (pr₁ n m) :=
  of_charts (@Flat) forget_flat

end IsoComm.V19.Hilb.Glued
