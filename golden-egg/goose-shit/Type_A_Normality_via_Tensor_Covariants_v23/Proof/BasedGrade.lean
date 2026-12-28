import Proof.Based

/-!
# Homogeneous projections of based determinants

A grading assigns arbitrary weights to the two plane coordinates and to the
colours, independently of the slot. Every decorated determinant is homogeneous
for every such grading. Thus the same spanning property holds in each graded
piece, including the simultaneous grading by both coordinates and all colours.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n r : ℕ} {M : Type*} [AddCommMonoid M]

def rowWeight (f : Fin r → M) (u v : M) : VarsR n r → M
  | .inl (s,_) => f s
  | .inr (.inl _) => u
  | .inr (.inr _) => v

def degreeWeight (n r : ℕ) : VarsR n r → ℕ × ℕ × (Fin r → ℕ) :=
  rowWeight (fun s => (0,0,Pi.single s 1)) (1,0,0) (0,1,0)

variable (f : Fin r → M) (u v : M)

theorem detTerm_row_homogeneous (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    IsWeightedHomogeneous (rowWeight f u v) (detTerm rows a b)
      (∑ i, (f (rows i) + a i • u + b i • v)) := by
  rw [detTerm, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro e _
  have hsign : IsWeightedHomogeneous (rowWeight f u v) ((e.sign : ℤ) : PolyR n r) 0 := by
    simpa using isWeightedHomogeneous_C (rowWeight (n := n) f u v) ((e.sign : ℤ) : ℂ)
  have hrow (i : Fin n) : IsWeightedHomogeneous (rowWeight f u v)
      ((X (.inl (rows (e i),i)) : PolyR n r) * X (.inr (.inl i)) ^ a (e i) *
        X (.inr (.inr i)) ^ b (e i)) (f (rows (e i)) + a (e i) • u + b (e i) • v) :=
    ((isWeightedHomogeneous_X ℂ (rowWeight f u v) (.inl (rows (e i),i))).mul
      ((isWeightedHomogeneous_X ℂ (rowWeight f u v) (.inr (.inl i))).pow (a (e i)))).mul
      ((isWeightedHomogeneous_X ℂ (rowWeight f u v) (.inr (.inr i))).pow (b (e i)))
  have he := hsign.mul (IsWeightedHomogeneous.prod Finset.univ _ _ (fun i _ => hrow i))
  rw [zero_add, Equiv.sum_comp e (fun i => f (rows i) + a i • u + b i • v)] at he
  exact he

variable {d : ℕ} {S : Set (Fin r)} {Q : PolyR n r}

/-- Induction by adding homogeneous generated polynomials of fixed determinant
degree. The weight may take values in any additive commutative monoid. -/
theorem Generated.homogeneous_induction (hQ : Generated d Q)
    (motive : PolyR n r → Prop)
    (add : ∀ P Q, motive P → motive Q → motive (P + Q))
    (hom : ∀ P m, Generated d P → IsWeightedHomogeneous (rowWeight f u v) P m → motive P) :
    motive Q := by
  induction hQ generalizing motive with
  | zero d => exact hom 0 0 (.zero _) (isWeightedHomogeneous_zero ℂ _ _)
  | const c => exact hom _ _ (.const c) (isWeightedHomogeneous_C _ _)
  | add _ _ h k => exact add _ _ (h motive add hom) (k motive add hom)
  | x i _ h =>
    refine h (fun P => motive (P * (X (.inr (.inl i)) : PolyR n r))) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.x i) (k.mul (isWeightedHomogeneous_X ℂ (rowWeight (n := n) f u v) (.inr (.inl i))))
  | y i _ h =>
    refine h (fun P => motive (P * (X (.inr (.inr i)) : PolyR n r))) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.y i) (k.mul (isWeightedHomogeneous_X ℂ (rowWeight (n := n) f u v) (.inr (.inr i))))
  | det rows a b _ h =>
    refine h (fun P => motive (P * detTerm rows a b)) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.det rows a b) (k.mul (detTerm_row_homogeneous f u v rows a b))

theorem Based.homogeneous_induction (hQ : Based S Q) (motive : PolyR n r → Prop)
    (add : ∀ P Q, motive P → motive Q → motive (P + Q))
    (hom : ∀ P m, Based S P → IsWeightedHomogeneous (rowWeight f u v) P m → motive P) :
    motive Q := by
  induction hQ generalizing motive with
  | zero => exact hom 0 0 .zero (isWeightedHomogeneous_zero ℂ _ _)
  | add _ _ h k => exact add _ _ (h motive add hom) (k motive add hom)
  | @smul Q c hc _ h =>
    apply hc.homogeneous_induction f u v (fun c => motive (c * Q))
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro c m hc hm
      apply h (fun P => motive (c * P))
      · intro P Q h k; rw [mul_add]; exact add _ _ h k
      · intro P l h k
        exact hom _ _ (h.smul c hc) (hm.mul k)
  | det rows a b h =>
    exact hom _ _ (.det rows a b h) (detTerm_row_homogeneous f u v rows a b)

theorem Based.component (m : M) (hQ : Based S Q) :
    Based S (weightedHomogeneousComponent (rowWeight f u v) m Q) := by
  apply hQ.homogeneous_induction f u v
    (fun P => Based S (weightedHomogeneousComponent (rowWeight f u v) m P))
  · intro P Q h k; rw [map_add]; exact h.add k
  · intro P l h k
    by_cases he : m = l
    · rw [he, k.weightedHomogeneousComponent_same]; exact h
    · rw [k.weightedHomogeneousComponent_ne _ he]; exact .zero

theorem Generated.component (m : M) (hQ : Generated d Q) :
    Generated d (weightedHomogeneousComponent (rowWeight f u v) m Q) := by
  apply hQ.homogeneous_induction f u v
    (fun P => Generated d (weightedHomogeneousComponent (rowWeight f u v) m P))
  · intro P Q h k; rw [map_add]; exact h.add k
  · intro P l h k
    by_cases he : m = l
    · rw [he, k.weightedHomogeneousComponent_same]; exact h
    · rw [k.weightedHomogeneousComponent_ne _ he]; exact .zero _

theorem Based.multicomponent (a b : ℕ) (k : Fin r → ℕ) (hQ : Based S Q) :
    Based S (weightedHomogeneousComponent (degreeWeight n r) (a,b,k) Q) :=
  hQ.component (fun s => (0,0,Pi.single s 1)) (1,0,0) (0,1,0) (a,b,k)

theorem Generated.multicomponent (a b : ℕ) (k : Fin r → ℕ) (hQ : Generated d Q) :
    Generated d (weightedHomogeneousComponent (degreeWeight n r) (a,b,k) Q) :=
  hQ.component (fun s => (0,0,Pi.single s 1)) (1,0,0) (0,1,0) (a,b,k)

end IsoComm.Chart
