import Mathlib.RingTheory.Valuation.LocalSubring
import Proof.V19CxTransition
import Proof.V19CxOver

/-!
# Valuation criterion for specialization of a point on an alternant chart

A point lying over a generalization of P first determines a valuation
ring centered at P. We then use an alternant of maximal value as the
denominator. All the coordinates of the new chart lie in that ring.
-/

noncomputable section
namespace IsoComm.V19.Compress
open IsLocalRing
variable {R L : Type} [CommRing R] [Field L] (P : Ideal R) [P.IsPrime]

lemma valuation_center (f : R →+* L) (hf : ∀ b ∈ P.primeCompl, f b ≠ 0) :
    ∃ (V : ValuationSubring L) (u : R →+* V), (∀ b, (u b : L) = f b) ∧
      ∀ b, b ∈ P ↔ u b ∈ maximalIdeal V := by
  let A := Localization.AtPrime P
  have h : ∀ y : P.primeCompl, IsUnit (f y.val) :=
    fun y => isUnit_iff_ne_zero.mpr (hf y y.property)
  let l : A →+* L := IsLocalization.lift h
  obtain ⟨V,hl,hl'⟩ := exists_factor_valuationRing l
  let g : A →+* V := l.codRestrict V.toSubring hl
  refine ⟨V,g.comp (algebraMap R A),fun b => IsLocalization.lift_eq h b,fun b => ?_⟩
  have : IsLocalHom g := hl'
  rw [RingHom.comp_apply,mem_maximalIdeal,map_mem_nonunits_iff,← mem_maximalIdeal,
    IsLocalization.AtPrime.to_map_mem_maximal_iff A P]

lemma valuation_pivot {t : ℕ} (V : ValuationSubring L) (x : Fin t → L)
    (i : Fin t) (hi : x i ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ k, x k / x j ∈ V := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => V.valuation (x k))
    ⟨i,Finset.mem_univ _⟩
  have h (k : Fin t) := (V.valuation_le_iff (x k) (x j)).mp (hj k (Finset.mem_univ _))
  have hne : x j ≠ 0 := by
    obtain ⟨a,ha⟩ := h i
    intro hz
    exact hi (by rw [← ha,hz,mul_zero])
  refine ⟨j,hne,fun k => ?_⟩
  obtain ⟨a,ha⟩ := h k
  rw [← ha,mul_div_cancel_right₀ _ hne]
  exact a.property

end IsoComm.V19.Compress

namespace IsoComm.V19.Hilb.Shrink
open Cx Compress IsLocalRing

variable {n m : ℕ} {i : Fin (count n m)} {L : Type} [Field L]
  (P : Ideal (R n m)) [P.IsPrime]

theorem specialize (f : chart i →+* L)
    (hf : ∀ b ∈ P.primeCompl, f (algebraMap (R n m) _ b) ≠ 0) :
    ∃ (j : Fin (count n m)) (g : chart j →+* L) (q : Ideal (chart j)),
      q.IsPrime ∧ P = Ideal.under (R n m) q ∧ (∀ x, g x = 0 → x ∈ q) ∧
      (∀ p : R n m, g (algebraMap (R n m) _ p) = f (algebraMap (R n m) _ p)) ∧
      ∀ k, g (coord j k) = f (coord i k) / f (coord i j) := by
  obtain ⟨V,u,hu,hu'⟩ := valuation_center P (f.comp (algebraMap (R n m) _)) hf
  obtain ⟨j,hj,hj'⟩ := valuation_pivot V (fun k => f (coord i k)) i (by simp)
  obtain ⟨g,hg,hg'⟩ := transition f hj
  have hbase (p : R n m) : g (algebraMap (R n m) _ p) = (u p : L) := by
    rw [hg,hu,RingHom.comp_apply]
  have hv : ∀ x, g x ∈ V.toSubring := image_mem V.toSubring g
    (fun p => by rw [hbase]; exact (u p).property)
    (fun k => by rw [hg']; exact hj' k)
  let φ : chart j →+* V := g.codRestrict V.toSubring hv
  let q := Ideal.comap φ (maximalIdeal V)
  refine ⟨j,g,q,Ideal.comap_isPrime _ _,?_,?_,hg,hg'⟩
  · ext p
    have he : φ (algebraMap (R n m) _ p) = u p := Subtype.ext (hbase p)
    unfold q
    rw [Ideal.under,Ideal.mem_comap,Ideal.mem_comap,he]
    exact hu' p
  · intro x hx
    have he : φ x = 0 := Subtype.ext hx
    unfold q
    rw [Ideal.mem_comap,he]
    exact zero_mem _

end IsoComm.V19.Hilb.Shrink
