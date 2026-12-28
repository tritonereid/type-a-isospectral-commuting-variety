import Proof.StairExps
import Proof.WordPoly
import Proof.RowWeights
import Proof.DetCriterion

/-!
# A basis for the fully polarized piece

The row grading selects exactly one column at each step and the column
grading requires every colour to occur d times. The remaining exponents
are unrestricted. We retain the second coordinates as the coefficient ring.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial

variable {n m d : ℕ}

lemma sub_poly (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ) :
    Project.substPoly (yEmbedding n m) (poly S F) = ∑ z ∈ S, monomial (exps z) (F z) := by
  rw [poly,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← exps_mon z]
  exact Word.sub_mono (exps_y z) _

lemma outside_exps (z : Idx n m) : Project.outside (yEmbedding n m) (exps z) = exps z := by
  ext s
  by_cases hs : s ∈ Set.range (yEmbedding n m)
  · obtain ⟨i,rfl⟩ := hs
    rw [Project.outside_in]
    rfl
  exact Project.outside_out _ _ hs

theorem yCoeff_poly (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ)
    (z : Idx n m) : yCoeff (exps z) (poly S F) = if z ∈ S then F z else 0 := by
  unfold yCoeff Project.block
  rw [sub_poly,outside_exps,coeff_sum]
  simp only [coeff_monomial,exps_injective.eq_iff,Finset.sum_ite_eq]

theorem poly_inj {S : Finset (Idx n m)} {F G : Idx n m → MvPolynomial (Fin n) ℂ}
    (h : poly S F = poly S G) (z : Idx n m) (hz : z ∈ S) : F z = G z := by
  have hh := congrArg (yCoeff (exps z)) h
  simpa only [yCoeff_poly,ite_eq_left hz] using hh

lemma exps_of_support {P : PolyR n m}
    (hw : IsWeightedHomogeneous (columnWeight n m) P (fun _ => d))
    (hr : IsWeightedHomogeneous (rowWeights n m) P (fun _ => 1))
    {q : VarsR n m →₀ ℕ} (hq : q ∈ (Project.substPoly (yEmbedding n m) P).support) :
    ∃ z : Idx n m, q = exps z ∧ ∀ i, degree z.2 i = d := by
  have he : (Project.substPoly (yEmbedding n m) P).coeff q ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hq
  rw [P.as_sum,map_sum,coeff_sum] at he
  obtain ⟨p,hp,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Project.subst_monomial,coeff_monomial] at hh
  have hqp : q = Project.outside (yEmbedding n m) p := by
    split at hh
    · assumption
    contradiction
  have hl (t : Fin m) : ∑ i, p (.inl (t,i)) = 1 := by
    rw [← rowWeights_apply,hr (MvPolynomial.mem_support_iff.mp hp)]
  choose c hc using fun t => Row.choose_one (hl t)
  refine ⟨(fun i => p (xVar i),c), ?_, ?_⟩
  · rw [hqp]
    ext (⟨t,i⟩|i|i)
    · rw [Project.outside_out _ _ (by rintro ⟨k,h⟩; cases h)]
      exact hc t i
    · rw [Project.outside_out _ _ (by rintro ⟨k,h⟩; cases h)]
      rfl
    · exact Project.outside_in (yEmbedding n m) p i
  · intro i
    have hd := congrFun (hw (MvPolynomial.mem_support_iff.mp hp)) i
    rw [weight_apply] at hd
    simpa only [hc,degree,Finset.card_filter,eq_comm] using hd

theorem poly_exists {P : PolyR n m}
    (hw : IsWeightedHomogeneous (columnWeight n m) P (fun _ => d))
    (hr : IsWeightedHomogeneous (rowWeights n m) P (fun _ => 1)) :
    ∃ (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ),
      (∀ z ∈ S, ∀ i, degree z.2 i = d) ∧ P = poly S F := by
  let Q := Project.substPoly (yEmbedding n m) P
  let S := Q.support.preimage exps exps_injective.injOn
  let F (z : Idx n m) := Q.coeff (exps z)
  refine ⟨S,F,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw',hd⟩ := exps_of_support hw hr (Finset.mem_preimage.mp hz)
    rwa [exps_injective hw']
  · apply Word.sub_inj
    rw [sub_poly]
    change Q = _
    rw [Q.as_sum]
    refine Finset.sum_bij' (fun p hp => (exps_of_support hw hr hp).choose)
      (fun z _ => exps z) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_preimage,← (exps_of_support hw hr hp).choose_spec.1]
      exact hp
    · exact fun _ hz => Finset.mem_preimage.mp hz
    · exact fun p hp => (exps_of_support hw hr hp).choose_spec.1.symm
    · intro z hz
      exact exps_injective (exps_of_support hw hr (Finset.mem_preimage.mp hz)).choose_spec.1.symm
    · intro p hp
      unfold F
      rw [← (exps_of_support hw hr hp).choose_spec.1]
end IsoComm.Chart.Stair
