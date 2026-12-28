import Proof.ThreeVandermonde
import Proof.PairLift
import Proof.RowDegree
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Affine restriction preserves the degree and collision constraints
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Chart

variable {m d : ℕ} {Q : H}

theorem select_weight (r i : Fin 4) (j : Fin 3) :
    IsWeightedHomogeneous (edgeWeight (indicator r) (fun _ => 0)) (selectRow i j)
      (indicator r i) := by
  fin_cases j
  · exact isWeightedHomogeneous_X ℂ (edgeWeight (indicator r) (fun _ => 0)) (.inl i)
  · exact isWeightedHomogeneous_X ℂ (edgeWeight (indicator r) (fun _ => 0)) (.inr (.inl i))
  · exact isWeightedHomogeneous_zero _ _ _

theorem normal_u (h : IsWeightedHomogeneous (Row.rowWeight 1) Q m) :
    IsWeightedHomogeneous u4 (normal 0 0 Q) m := by
  apply weighted_map _ h
  rintro (⟨i,j⟩ | (j | j))
  · rw [normal_X,normalVar,Row.rowWeight]
    fin_cases i
    · exact isWeightedHomogeneous_one _ _
    · simp; exact select_weight 0 0 j
    · simp; exact select_weight 0 3 j
  · rw [normal_X,normalVar]
    exact (select_weight 0 1 j).add (isWeightedHomogeneous_X ℂ u4 (.inr (.inr 0)))
  · rw [normal_X,normalVar]
    exact (select_weight 0 2 j).add (isWeightedHomogeneous_X ℂ u4 (.inr (.inr 1)))

theorem normal_v (h : IsWeightedHomogeneous (Row.rowWeight 2) Q m) :
    IsWeightedHomogeneous v4 (normal 0 0 Q) m := by
  apply weighted_map _ h
  rintro (⟨i,j⟩ | (j | j))
  · rw [normal_X,normalVar,Row.rowWeight]
    fin_cases i
    · exact isWeightedHomogeneous_one _ _
    · simp; exact select_weight 3 0 j
    · simp; exact select_weight 3 3 j
  · rw [normal_X,normalVar]
    exact (select_weight 3 1 j).add (isWeightedHomogeneous_X ℂ v4 (.inr (.inr 0)))
  · rw [normal_X,normalVar]
    exact (select_weight 3 2 j).add (isWeightedHomogeneous_X ℂ v4 (.inr (.inr 1)))

def fromSlot (l : Fin 3) : Fin 3 := if l = 2 then 0 else 2
def toSlot (l : Fin 3) : Fin 3 := if l = 0 then 0 else 1

theorem from_ne_to (l : Fin 3) : fromSlot l ≠ toSlot l := by
  fin_cases l <;> decide

def velocities (j : Fin 3) : VarsR 3 3 → Polynomial D
  | .inl (i,k) => Polynomial.C (if i = 0 then (if k = j then 0 else 1)
      else if i = 1 then selectRow 0 k else selectRow 3 k)
  | .inr (.inl k) => Polynomial.C (selectRow 1 k + (if k = j then 0 else z 4 0))
  | .inr (.inr k) => Polynomial.C (selectRow 2 k + (if k = j then 0 else z 4 1))

set_option maxHeartbeats 800000 in
theorem normal_arc (l : Fin 3) :
    (edgeArc l).comp (normal 0 0) =
      aeval (pairArc (fromSlot l) (toSlot l) (velocities (toSlot l))) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩ | (j | j))
  · fin_cases l <;> fin_cases j <;> fin_cases i <;>
      simp [normalVar,selectRow,pairArc,gVar,fromSlot,toSlot,velocities,arcX,arcY]
  · fin_cases l <;> fin_cases j <;>
      simp [normalVar,selectRow,pairArc,xVar,fromSlot,toSlot,velocities,arcX,arcY] <;> ring
  · fin_cases l <;> fin_cases j <;>
      simp [normalVar,selectRow,pairArc,yVar,fromSlot,toSlot,velocities,arcX,arcY] <;> ring

theorem normal_good (h : PairDivisible d Q) : Good d (normal 0 0 Q) := by
  intro l
  rw [← AlgHom.comp_apply,normal_arc]
  exact h.lift (from_ne_to l) _

def SlotDegree (d : ℕ) (Q : H) : Prop :=
  IsWeightedHomogeneous (columnWeight 3 3) Q (fun _ => d)

theorem SlotDegree.map_bound (h : SlotDegree d Q) (φ : H →ₐ[ℂ] D)
    (j : Fin 3) (s : EV 4)
    (hv : ∀ i, (φ (X i)).degreeOf s ≤ columnWeight 3 3 i j) :
    (φ Q).degreeOf s ≤ d := by
  refine map_degree_le φ s (fun i => columnWeight 3 3 i j) ?_ hv
  intro v hv
  have he := congrFun (h (mem_support_iff.mp hv)) j
  rw [Finsupp.weight_eq_sum,Finset.sum_apply] at he
  rw [Finsupp.weight_eq_sum]
  exact he.le

theorem eig_bound (j : Fin 3) (i : Fin 4) (c : Fin 2) (hi : i ≠ 0)
    (s : EV 4) (hs : s = .inl 0 ∨ s = .inr (.inl 0)) :
    (selectRow i j + z 4 c).degreeOf s ≤ 0 := by
  apply (degreeOf_add_le _ _ _).trans
  rcases hs with rfl|rfl <;> fin_cases j <;> simp [selectRow,x,y,z,degreeOf_X,hi.symm]

set_option maxHeartbeats 700000 in
theorem SlotDegree.fit (h : SlotDegree d Q) (ht : ∀ t : D, normal t 0 Q = normal 0 0 Q) :
    Fit d (normal 0 0 Q) := by
  constructor
  · apply h.map_bound _ 0
    rintro (⟨i,j⟩ | (j | j))
    · fin_cases i <;> fin_cases j <;>
        simp [normalVar,selectRow,columnWeight,x,y,degreeOf_X]
    · rw [normal_X,normalVar]; exact eig_bound j 1 0 (by decide) _ (.inl rfl)
    · rw [normal_X,normalVar]; exact eig_bound j 2 1 (by decide) _ (.inl rfl)
  · apply h.map_bound _ 1
    rintro (⟨i,j⟩ | (j | j))
    · fin_cases i <;> fin_cases j <;>
        simp [normalVar,selectRow,columnWeight,x,y,degreeOf_X]
    · rw [normal_X,normalVar]; exact eig_bound j 1 0 (by decide) _ (.inr rfl)
    · rw [normal_X,normalVar]; exact eig_bound j 2 1 (by decide) _ (.inr rfl)
  · rw [← ht (-y 0),← AlgHom.comp_apply]
    apply h.map_bound _ 2
    rintro (⟨i,j⟩ | (j | j))
    · fin_cases i <;> fin_cases j <;>
        simp [normalVar,selectRow,columnWeight] <;>
        simp [x,y,degreeOf_X]
    · change _ ≤ 0
      rw [AlgHom.comp_apply,normal_X,normalVar,map_add,tilt_z,
          show tilt 1 (selectRow 1 j) = selectRow 1 j by fin_cases j <;> simp [selectRow]]
      exact eig_bound j 1 0 (by decide) _ (.inr rfl)
    · change _ ≤ 0
      rw [AlgHom.comp_apply,normal_X,normalVar,map_add,tilt_z,
          show tilt 1 (selectRow 2 j) = selectRow 2 j by fin_cases j <;> simp [selectRow]]
      exact eig_bound j 2 1 (by decide) _ (.inr rfl)

end IsoComm.Three
