import Proof.RowWeights
import Proof.RowExact
import Proof.Highest

/-!
# Polarization preserves the interpolation tests

Row dilation preserves collision divisibility. Distinct row degrees have
distinct eigenvalues for doubling, so each row-degree projection preserves
the condition as well. In particular, after adding an independent direction
to a row, its linear term is still divisible along all collision arcs.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial FischerRows

variable {n r d : ℕ} {P : PolyR n r}

namespace PolarStep

theorem component_pair (i : Fin r) (k : ℕ) (hp : PairDivisible d P) :
    PairDivisible d (weightedHomogeneousComponent (Row.rowWeight i) k P) := by
  induction P using WellFounded.induction (measure (fun Q : PolyR n r => Q.support.card)).wf with
  | h P ih =>
    by_cases hw : IsWeightedHomogeneous (Row.rowWeight i) P k
    · rw [hw.weightedHomogeneousComponent_same]
      exact hp
    unfold IsWeightedHomogeneous at hw
    push Not at hw
    obtain ⟨m,hm,hne⟩ := hw
    let l := Finsupp.weight (Row.rowWeight i) m
    let Q := Row.subst (Row.double i) P - C ((2 : ℂ)^l) * P
    have hc (u) : Q.coeff u =
        ((2 : ℂ) ^ Finsupp.weight (Row.rowWeight i) u - 2^l) * P.coeff u := by
      rw [show Q = _ from rfl,AddMonoidAlgebra.coeff_sub,sub_apply,Row.double_coeff,
        coeff_C_mul,sub_mul]
    have hs : Q.support ⊂ P.support := by
      have hsub : Q.support ⊆ P.support := by
        intro u hu
        apply mem_support_iff.mpr
        exact right_ne_zero_of_mul ((hc u) ▸ mem_support_iff.mp hu)
      exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨m,mem_support_iff.mpr hm,
        notMem_support_iff.mpr (by rw [hc,show Finsupp.weight (Row.rowWeight i) m = l from rfl,
          sub_self,zero_mul])⟩
    have hq : PairDivisible d Q := by
      intro a b hab g x y c u v
      unfold Q
      rw [← double_act,pairPolynomial,map_sub,map_mul]
      exact dvd_sub (act_pair _ hp a b hab g x y c u v)
        (dvd_mul_of_dvd_right (hp a b hab g x y c u v) _)
    let z : ℂ := (2 : ℂ)^k - 2^l
    have hz : z ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      apply hne
      apply Nat.pow_right_injective (a := 2) le_rfl
      change (2 : ℕ)^l = 2^k
      exact_mod_cast he.symm
    have he : weightedHomogeneousComponent (Row.rowWeight i) k Q =
        C z * weightedHomogeneousComponent (Row.rowWeight i) k P := by
      apply MvPolynomial.ext
      intro u
      rw [coeff_C_mul,coeff_weightedHomogeneousComponent,coeff_weightedHomogeneousComponent,hc]
      split
      · rename_i hu
        rw [hu]
      · rw [mul_zero]
    have hh := ih Q (Finset.card_lt_card hs) hq
    intro a b hab g x y c u v
    have hd := dvd_mul_of_dvd_right (hh a b hab g x y c u v)
      (aeval (pairVar a b g x y c u v) (C z⁻¹))
    rw [he,pairPolynomial,← map_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hd
    exact hd

lemma polar_component (i : Fin r) (P : PolyR n r) :
    Row.polar i P =
      weightedHomogeneousComponent (Row.rowWeight (Fin.last r)) 1 (Row.subst (Row.shiftRows i) P) := by
  rw [Row.polar_eq]
  change weightedHomogeneousComponent (Row.auxWeight n r 1) 1 _ = _
  apply MvPolynomial.ext
  intro m
  have hw : Finsupp.weight (Row.auxWeight n r 1) m = 1 ↔
      Finsupp.weight (Row.rowWeight (Fin.last r)) m = 1 := by
    constructor
    · intro h
      have h' := congrFun h (Fin.last 0)
      rw [Row.aux_weight,Fin.natAdd_last] at h'
      exact h'
    · intro h
      funext a
      rw [Subsingleton.elim a (Fin.last 0),Row.aux_weight,Fin.natAdd_last]
      exact h
  simp only [coeff_weightedHomogeneousComponent,hw]

def shift (i : Fin r) (a : Fin r) (b : Fin (r+1)) : ℂ :=
  (if b = a.castSucc then 1 else 0) + if a = i then (if b = Fin.last r then 1 else 0) else 0

lemma shift_act (i : Fin r) : act (n := n) (shift i) = Row.subst (Row.shiftRows i) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨a,j⟩|s)
  · rw [act_entry]
    change _ = Row.subst _ (Row.v a j)
    rw [Row.subst_v]
    by_cases ha : a = i <;>
      simp [shift,ha,apply_ite C,ite_mul,add_mul,Finset.sum_add_distrib,Row.shiftRows,Row.v]
  · rw [act_eig,Row.subst_eig]

lemma polar_pair (i : Fin r) (hp : PairDivisible d P) :
    PairDivisible d (Row.polar i P) := by
  rw [polar_component,← shift_act]
  exact component_pair _ _ (act_pair _ hp)

lemma polar_weight (i : Fin r) (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) :
    IsWeightedHomogeneous (columnWeight n (r+1)) (Row.polar i P) (fun _ => d) := by
  rw [polar_component,← shift_act]
  intro m hm
  rw [coeff_weightedHomogeneousComponent] at hm
  split at hm
  · exact act_weight _ hw hm
  · contradiction

end PolarStep
end IsoComm.Chart
