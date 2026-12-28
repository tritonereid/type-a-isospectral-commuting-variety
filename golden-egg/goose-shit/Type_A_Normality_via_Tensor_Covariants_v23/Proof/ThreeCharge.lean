import Proof.ThreeReserve

/-!
# Degree control in three-diagonal interpolation

A factor containing two or three occurrences of the distinguished coordinate
exchanges the excess with reserved factors. The result lifts to decorated
determinants also after reintroducing the required Vandermonde power.
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial

variable {d m : ℕ} {P : A}

def cost (i : Fin 3) : ℕ := if i = 0 then 1 else 0
def uWeight : EV 3 → ℕ := edgeWeight cost (fun _ => 0)

theorem charge_wedge (i j : Fin 3) : Charge 1 (cost i + cost j) (wedge i j) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; rw [wedge,mul_comm,sub_self]; exact .zero _ _
    · simpa [cost,hj] using Charge.active (lift_wedge 0 j)
  · by_cases hj : j = 0
    · subst j; simpa [cost,hi] using Charge.active (lift_wedge i 0)
    · simpa [cost,hi,hj] using Charge.pure (.wedge i j hi hj)

theorem charge_cube_small (i j k : Fin 3) (h : cost i + cost j + cost k ≤ 1) :
    Charge 1 (cost i + cost j + cost k) (cube i j k) := by
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := by intro e; simp [e,cost] at h; omega
    have hk : k ≠ 0 := by intro e; simp [e,cost,hj] at h
    simpa [cost,hj,hk] using Charge.active (lift_cube_left hj hk)
  by_cases hj : j = 0
  · subst j
    have hk : k ≠ 0 := by intro e; simp [e,cost,hi] at h
    simpa [cost,hi,hk] using Charge.active (lift_cube_right hi hk)
  by_cases hk : k = 0
  · subst k; simpa [cost,hi,hj] using Charge.active (lift_cube_diff hi hj)
  simpa [cost,hi,hj,hk] using Charge.pure (.cube i j k hi hj hk)

theorem charge_cube (i j k : Fin 3) :
    Charge 1 (cost i + cost j + cost k) (cube i j k) := by
  generalize he : cost i + cost j + cost k = m
  induction m using Nat.strong_induction_on generalizing i j k with
  | ind m ih =>
    by_cases hm : m ≤ 1
    · subst m; exact charge_cube_small _ _ _ hm
    by_cases hi : i = 0
    · subst i
      rw [show cube 0 j k = atom 0 0 * (y j * (x k-y k)) by
        simp [atom,cube,mul_assoc], show m = (m-1)+1 by omega]
      apply Charge.exchange 0 (by omega)
      intro i hi
      rw [show atom 0 i * (y j * (x k-y k)) = cube i j k by simp [atom,cube,mul_assoc]]
      apply ih _ (by omega)
      simp [cost,hi] at he ⊢
      omega
    by_cases hj : j = 0
    · subst j
      rw [show cube i 0 k = atom 1 0 * (x i * (x k-y k)) by
        simp [atom,cube,mul_assoc,mul_left_comm],show m = (m-1)+1 by omega]
      apply Charge.exchange 1 (by omega)
      intro j hj
      rw [show atom 1 j * (x i * (x k-y k)) = cube i j k by
        simp [atom,cube,mul_assoc,mul_left_comm]]
      apply ih _ (by omega)
      simp [cost,hj] at he ⊢
      omega
    simp [cost,hi,hj] at he
    split at he <;> omega

theorem charge_var (s : EV 3) : Charge 0 (uWeight s) (X s) := by
  rcases s with i | (i | i)
  · by_cases hi : i = 0
    · subst i; exact Charge.atom_zero 0
    · change Charge 0 (cost i) (x i)
      rw [cost,ite_eq_right hi]
      exact .active (Lift.x_ne hi)
  · by_cases hi : i = 0
    · subst i; exact Charge.atom_zero 1
    · change Charge 0 (cost i) (y i)
      rw [cost,ite_eq_right hi]
      exact .active (Lift.y_ne hi)
  · exact Charge.active (Lift.translation i)

theorem charge_base (P : A) (motive : A → Prop)
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (hom : ∀ P m, Charge 0 m P → IsWeightedHomogeneous uWeight P m → motive P) :
    motive P := by
  induction P using MvPolynomial.induction_on generalizing motive with
  | C a => exact hom _ 0 (.active (.const a)) (isWeightedHomogeneous_C _ _)
  | add _ _ h k => exact add _ _ (h motive add hom) (k motive add hom)
  | mul_X P s h =>
    refine h (fun P => motive (P * (X s : A))) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.mul (charge_var s)) (k.mul (isWeightedHomogeneous_X ℂ uWeight s))

theorem Edge.charge_pieces (h : Edge d P) (motive : A → Prop)
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (hom : ∀ P m, Charge d m P → IsWeightedHomogeneous uWeight P m → motive P) :
    motive P := by
  induction h generalizing motive with
  | zero => exact hom _ 0 (.zero _ _) (isWeightedHomogeneous_zero ℂ _ _)
  | base P => exact charge_base P _ add hom
  | add _ _ h k => exact add _ _ (h motive add hom) (k motive add hom)
  | wedge i j _ h =>
    refine h (fun P => motive (P * Three.wedge i j)) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.mul (charge_wedge i j)) (k.mul (wedge_degree cost (fun _ => 0) i j))
  | cube i j k _ h =>
    refine h (fun P => motive (P * Three.cube i j k)) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h l
      exact hom _ _ (h.mul (charge_cube i j k)) (l.mul (cube_degree cost (fun _ => 0) i j k))

theorem Edge.charge (h : Edge d P) (hw : IsWeightedHomogeneous uWeight P m) :
    Charge d m P := by
  rw [← hw.weightedHomogeneousComponent_same]
  refine h.charge_pieces (fun P => Charge d m (weightedHomogeneousComponent uWeight m P)) ?_ ?_
  · intro P Q h k; rw [map_add]; exact h.add k
  · intro P l h k
    by_cases he : m = l
    · subst l; rw [k.weightedHomogeneousComponent_same]; exact h
    · rw [k.weightedHomogeneousComponent_ne _ he]; exact .zero _ _

theorem Reserve.lift {p a : ℕ} (h : Reserve p a P) : Lift (a+p) P := by
  induction h with
  | zero => exact .zero _
  | base h => exact h
  | add _ _ h k => exact h.add k
  | extra _ k h => exact h.mul k.lift

theorem Good.lift (h : Good d P) (hw : IsWeightedHomogeneous uWeight P m) (hm : m ≤ d) :
    Lift d P := by
  have hR := h.edge.charge hw 0 0 1 (.base .one) (by omega)
  simp only [zero_add,mul_one] at hR
  simpa [Nat.add_sub_of_le hm] using hR.lift

theorem Good.balanced (h : Good d P) (hw : IsWeightedHomogeneous uWeight P m) (hm : m ≤ d) :
    Lift (m + 2 * (d-m)) (E^(d-m) * P) := by
  have hR := h.edge.charge hw 0 0 1 (.base .one) (by omega)
  simp only [zero_add,mul_one] at hR
  exact hR.balance

end IsoComm.Three
