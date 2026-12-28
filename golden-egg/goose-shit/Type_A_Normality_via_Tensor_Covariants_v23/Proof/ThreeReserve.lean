import Proof.ThreeFactors

/-!
# Reserving pure factors in a product

A product of total u-degree m at most d can be rewritten with at least d−m
pure spectral factors. Each appearance of the second matrix row consumes at
most one reserved factor. This tracks products of all degrees simultaneously.
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial

variable {a b d e m l p : ℕ} {P Q R : A}

inductive Reserve : ℕ → ℕ → A → Prop
  | zero (p a : ℕ) : Reserve p a 0
  | base {a : ℕ} {P : A} (h : Lift a P) : Reserve 0 a P
  | add {p a : ℕ} {P Q : A} : Reserve p a P → Reserve p a Q → Reserve p a (P+Q)
  | extra {p a : ℕ} {P Q : A} : Reserve p a P → Pure Q → Reserve (p+1) a (P*Q)

namespace Reserve

theorem neg (h : Reserve p a P) : Reserve p a (-P) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero _ _
  | base h => exact .base h.neg
  | add _ _ h k => rw [neg_add]; exact h.add k
  | extra _ k h => rw [← neg_mul]; exact h.extra k

theorem sub (h : Reserve p a P) (k : Reserve p a Q) : Reserve p a (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul_lift (h : Reserve p a P) (k : Lift b Q) : Reserve p (a+b) (P*Q) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero _ _
  | base h => exact .base (h.mul k)
  | add _ _ h l => rw [add_mul]; exact h.add l
  | extra _ l h => rw [mul_right_comm]; exact h.extra l

theorem eliminate (h : Reserve (p+1) a P) (motive : A → Prop)
    (zero : motive 0) (add : ∀ U V, motive U → motive V → motive (U+V))
    (extra : ∀ U V, Reserve p a U → Pure V → motive (U*V)) : motive P := by
  generalize he : p+1 = k at h
  induction h with
  | zero => exact zero
  | base => contradiction
  | add _ _ h k => exact add _ _ (h extra he) (k extra he)
  | extra h k => cases he; exact extra _ _ h k

theorem balance (h : Reserve p a P) : Lift (a+2*p) (E^p * P) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero _
  | base h => simpa using h
  | add _ _ h k => rw [mul_add]; exact h.add k
  | @extra p a P Q _ k h =>
    rw [show a + 2*(p+1) = a + 2*p + 2 by omega, pow_succ, mul_mul_mul_comm]
    exact h.mul k.balanced

end Reserve

/-- A single coordinate along a designated edge. -/
def atom (l i : Fin 3) : A := ![x i,y i,x i-y i] l

theorem Pure.exchange (h : Pure P) (l : Fin 3) (motive : A → Prop)
    (sub : ∀ U V, motive U → motive V → motive (U-V))
    (active : ∀ i : Fin 3, i ≠ 0 → ∀ Q, Lift 1 Q → motive (atom l i * Q)) :
    motive (atom l 0 * P) := by
  cases h with
  | wedge i j hi hj =>
    have he : atom l 0 * Three.wedge i j =
        atom l i * Three.wedge 0 j - atom l j * Three.wedge 0 i := by
      fin_cases l <;> simp [atom,Three.wedge] <;> ring
    rw [he]
    exact sub _ _ (active _ hi _ (lift_wedge _ _)) (active _ hj _ (lift_wedge _ _))
  | cube i j k hi hj hk =>
    fin_cases l
    · convert active i hi _ (lift_cube_left hj hk) using 1
      simp [atom,Three.cube]
      ring
    · convert active j hj _ (lift_cube_right hi hk) using 1
      simp [atom,Three.cube]
      ring
    · convert active k hk _ (lift_cube_diff hi hj) using 1
      simp [atom,Three.cube]
      ring

/-- An input of determinant degree d and u-degree m may be applied to any
reserve with enough pure factors. -/
def Charge (d m : ℕ) (P : A) : Prop :=
  ∀ p a R, Reserve p a R → m ≤ p+d → Reserve (p+d-m) (a+m) (P*R)

namespace Charge

theorem zero (d m : ℕ) : Charge d m 0 := by
  intro p a R _ _
  rw [zero_mul]; exact .zero _ _

theorem add (h : Charge d m P) (k : Charge d m Q) : Charge d m (P+Q) := by
  intro p a R hR hm
  rw [add_mul]
  exact (h _ _ _ hR hm).add (k _ _ _ hR hm)

theorem mul (h : Charge d m P) (k : Charge e l Q) : Charge (d+e) (m+l) (P*Q) := by
  intro p a R hR hm
  by_cases ht : m ≤ p+d
  · have g := k _ _ _ (h _ _ _ hR ht) (by omega)
    rw [show p+d-m+e-l = p+(d+e)-(m+l) by omega, add_assoc a,← mul_assoc,mul_comm Q P] at g
    exact g
  · have g := h _ _ _ (k _ _ _ hR (by omega)) (by omega)
    rw [show p+e-l+d-m = p+(d+e)-(m+l) by omega, add_assoc a,add_comm l m,← mul_assoc] at g
    exact g

theorem active (h : Lift d P) : Charge d d P := by
  intro p a R hR _
  rw [Nat.add_sub_cancel,mul_comm]
  exact hR.mul_lift h

theorem pure (h : Pure P) : Charge 1 0 P := by
  intro p a R hR _
  rw [Nat.sub_zero,Nat.add_zero,mul_comm]
  exact hR.extra h

theorem exchange (l : Fin 3) (hd : d ≤ m)
    (h : ∀ i : Fin 3, i ≠ 0 → Charge d m (atom l i * P)) :
    Charge d (m+1) (atom l 0 * P) := by
  intro p a R hR hm
  cases p with
  | zero => omega
  | succ p =>
    refine hR.eliminate (fun R => Reserve (p+1+d-(m+1)) (a+(m+1)) (atom l 0 * P * R)) ?_ ?_ ?_
    · rw [mul_zero]; exact .zero _ _
    · intro U V h k; rw [mul_add]; exact h.add k
    · intro U V hU hV
      rw [show atom l 0 * P * (U*V) = atom l 0 * V * (P*U) by ring]
      refine hV.exchange l (fun Z => Reserve (p+1+d-(m+1)) (a+(m+1)) (Z*(P*U))) ?_ ?_
      · intro S T h k; rw [sub_mul]; exact h.sub k
      · intro i hi T hT
        rw [show atom l i * T * (P*U) = (atom l i * P * U) * T by ring,
          show p+1+d-(m+1) = p+d-m by omega,← add_assoc a m 1]
        exact (h i hi p a U hU (by omega)).mul_lift hT

theorem atom_zero (l : Fin 3) : Charge 0 1 (atom l 0) := by
  rw [← mul_one (atom l 0)]
  apply exchange l (m := 0) le_rfl
  intro i hi
  rw [mul_one]
  apply active
  fin_cases l
  · exact Lift.x_ne hi
  · exact Lift.y_ne hi
  · exact (Lift.x_ne hi).sub (Lift.y_ne hi)

end Charge

end IsoComm.Three
