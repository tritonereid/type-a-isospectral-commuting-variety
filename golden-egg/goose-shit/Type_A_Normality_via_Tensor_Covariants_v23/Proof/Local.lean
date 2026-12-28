import Proof.Lagrange

/-!
# Local descent away from two independent equalities

An integral element is regular at any prime containing at most one
difference of second coordinates (up to sign). Hence it suffices to prove
transversality of distinct labelled differences in the coordinate ring.
-/

noncomputable section
namespace IsoComm
open MvPolynomial

variable {n : ℕ} {i j : Fin n}

def atMostOne (P : Ideal (Coord n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → eigB i - eigB j ∈ P →
    ∀ k l : Fin n, k ≠ i → k ≠ j → k ≠ l → eigB k - eigB l ∉ P

def DistinctTransverse (n : ℕ) : Prop :=
  ∀ i j k l : Fin n, i ≠ j → k ≠ i → k ≠ j → k ≠ l →
    Transverse (eigB i - eigB j) (eigB k - eigB l)

namespace Chart

lemma outer_eval (p : Param n) :
    eval (sample p) (outerPoly n i j) = value p (outerCoord i j) := by
  simp only [outerPoly,outerCoord,outerDisc,map_prod,map_sub,eval_X]
  rfl

theorem integral_outer (z : Norm n) (hij : i ≠ j) :
    ∃ d : ℕ, ∃ a : Coord n,
      algebraMap (Coord n) (Norm n) (outerCoord i j ^ d) * z =
        algebraMap (Coord n) (Norm n) a := by
  obtain ⟨d,Q,hQ,hw⟩ := exists_cleared z
  let w := algebraMap (Coord n) (Norm n) (outerCoord i j ^ d) * z
  have hw' : Cleared w d (Q * outerPoly n i j ^ d) := by
    intro p
    unfold w
    rw [map_mul,map_pow,outer_eval,hQ,map_mul,chartValue_base]
    change _ = _ * (value p (outerCoord i j ^ d) * _)
    rw [map_pow,mul_comm (value p (outerCoord i j) ^ d),mul_assoc]
  obtain ⟨a,ha⟩ := descend_of_generated hw' (interpolate_pair hij hw (hQ.pair i j hij))
  exact ⟨d,a,ha.symm⟩

theorem integral_regular (z : Norm n) : RegularOn (@atMostOne n) (z.val : Rat n) := by
  intro P hp hP
  by_cases h : ∃ i j : Fin n, i ≠ j ∧ eigB i - eigB j ∈ P
  · obtain ⟨i,j,hij,hij'⟩ := h
    have hn : outerCoord i j ∉ P := by
      unfold outerCoord outerDisc
      rw [hp.prod_mem_iff]
      rintro ⟨k,hk,hk'⟩
      rw [hp.prod_mem_iff] at hk'
      obtain ⟨l,hl,hl'⟩ := hk'
      obtain ⟨_,hki,hkj⟩ := Finset.mem_filter.mp hk
      exact hP i j hij hij' k l hki hkj (Finset.mem_erase.mp hl).1.symm hl'
    obtain ⟨d,a,ha⟩ := integral_outer z hij
    exact ⟨_,mt (hp.mem_of_pow_mem d) hn, a, congrArg Subtype.val ha⟩
  · have hn : discCoord n ∉ P := by
      unfold discCoord discr
      rw [hp.prod_mem_iff]
      rintro ⟨i,_,hi⟩
      rw [hp.prod_mem_iff] at hi
      obtain ⟨j,hj,hj'⟩ := hi
      exact h ⟨i,j,ne_of_gt (Finset.mem_Iio.mp hj),hj'⟩
    obtain ⟨d,a,ha⟩ := integral_discr z
    exact ⟨_,mt (hp.mem_of_pow_mem d) hn, a, congrArg Subtype.val ha⟩

end Chart

theorem DistinctTransverse.normal (h : DistinctTransverse n) : IsIntegrallyClosed (Coord n) := by
  apply (isIntegrallyClosed_iff (Rat n)).mpr
  intro z hz
  refine (hartogs_of_transverse ?_ (Chart.integral_regular (n := n) ⟨z,hz⟩)).exists
  intro P _ hp
  unfold atMostOne at hp
  push Not at hp
  obtain ⟨i,j,hij,hij',k,l,hki,hkj,hkl,hkl'⟩ := hp
  exact ⟨_,_,h i j k l hij hki hkj hkl,hij',hkl'⟩

theorem theorem11_of_transverse (h : ∀ n, 2 < n → DistinctTransverse n) : Theorem11 := by
  intro n hn
  rcases le_or_gt n 2 with hs|hs
  · exact main_small hn hs
  · exact (main_iff_normal hn).mpr (h n hs).normal

end IsoComm
