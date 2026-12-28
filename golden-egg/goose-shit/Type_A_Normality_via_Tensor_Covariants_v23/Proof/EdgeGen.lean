import Proof.FischerProj

/-!
# Products vanishing on the three pair diagonals

Use the third point as origin. The two displacement vectors are called x and y.
A two-by-two minor and a product of one coordinate on each of the three edges
both vanish on every pair diagonal. The two additional variables record common
translations of the spectral coordinates.
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Fischer
open scoped ComplexConjugate

abbrev EV (r : ℕ) := Fin r ⊕ (Fin r ⊕ Fin 2)
abbrev EP (r : ℕ) := Pol (EV r)

variable {r s d e : ℕ}

def x (i : Fin r) : EP r := X (.inl i)
def y (i : Fin r) : EP r := X (.inr (.inl i))
def z (r : ℕ) (i : Fin 2) : EP r := X (.inr (.inr i))

def wedge (i j : Fin r) : EP r := x i * y j - y i * x j
def cube (i j k : Fin r) : EP r := x i * y j * (x k - y k)

inductive Edge : ℕ → EP r → Prop
  | zero (d : ℕ) : Edge d 0
  | base (P : EP r) : Edge 0 P
  | add {d : ℕ} {P Q : EP r} : Edge d P → Edge d Q → Edge d (P + Q)
  | wedge {d : ℕ} {P : EP r} (i j : Fin r) : Edge d P → Edge (d+1) (P * wedge i j)
  | cube {d : ℕ} {P : EP r} (i j k : Fin r) : Edge d P → Edge (d+1) (P * cube i j k)

namespace Edge

variable {P Q : EP r}

theorem coeff (A : EP r) (h : Edge d P) : Edge d (A * P) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero _
  | base => exact .base _
  | add _ _ h k => rw [mul_add]; exact h.add k
  | wedge i j _ h => rw [← mul_assoc]; exact h.wedge i j
  | cube i j k _ h => rw [← mul_assoc]; exact h.cube i j k

theorem mul (h : Edge d P) (k : Edge e Q) : Edge (d+e) (P * Q) := by
  induction k with
  | zero => rw [mul_zero]; exact .zero _
  | base => rw [mul_comm]; exact h.coeff _
  | add _ _ h k => rw [mul_add]; exact h.add k
  | wedge i j _ h => rw [← mul_assoc]; exact h.wedge i j
  | cube i j k _ h => rw [← mul_assoc]; exact h.cube i j k

theorem smul (a : ℂ) (h : Edge d P) : Edge d (a • P) := by
  rw [Algebra.smul_def]; exact h.coeff _

theorem sum {ι : Type*} {s : Finset ι} {f : ι → EP r}
    (h : ∀ i ∈ s, Edge d (f i)) : Edge d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

theorem of_wedge (i j : Fin r) : Edge 1 (Three.wedge i j) := by
  simpa using (base 1).wedge i j

theorem of_cube (i j k : Fin r) : Edge 1 (Three.cube i j k) := by
  simpa using (base 1).cube i j k

end Edge

def edgeWeight (u : Fin r → ℕ) (v : Fin 2 → ℕ) : EV r → ℕ := Sum.elim u (Sum.elim u v)

theorem wedge_degree (u : Fin r → ℕ) (v : Fin 2 → ℕ) (i j : Fin r) :
    IsWeightedHomogeneous (edgeWeight u v) (wedge i j) (u i + u j) :=
  ((isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inl i)).mul
    (isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inr (.inl j)))).sub
      ((isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inr (.inl i))).mul
        (isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inl j)))

theorem cube_degree (u : Fin r → ℕ) (v : Fin 2 → ℕ) (i j k : Fin r) :
    IsWeightedHomogeneous (edgeWeight u v) (cube i j k) (u i + u j + u k) :=
  ((isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inl i)).mul
    (isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inr (.inl j)))).mul
      ((isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inl k)).sub
        (isWeightedHomogeneous_X ℂ (edgeWeight u v) (.inr (.inl k))))

theorem Edge.pieces (u : Fin r → ℕ) (v : Fin 2 → ℕ) {P : EP r} (h : Edge d P)
    (motive : EP r → Prop) (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (hom : ∀ P m, Edge d P → IsWeightedHomogeneous (edgeWeight u v) P m → motive P) :
    motive P := by
  induction h generalizing motive with
  | zero => exact hom _ 0 (.zero _) (isWeightedHomogeneous_zero ℂ _ _)
  | base P =>
    induction P using MvPolynomial.induction_on' with
    | monomial m a =>
      refine hom _ (Finsupp.weight (edgeWeight u v) m) (.base _) ?_
      intro l hl
      rw [coeff_monomial] at hl
      split at hl
      · rename_i he; rw [he]
      · contradiction
    | add P Q h k => exact add _ _ h k
  | add _ _ h k => exact add _ _ (h motive add hom) (k motive add hom)
  | wedge i j _ h =>
    refine h (fun P => motive (P * Three.wedge i j)) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h k
      exact hom _ _ (h.wedge i j) (k.mul (wedge_degree u v i j))
  | cube i j k _ h =>
    refine h (fun P => motive (P * Three.cube i j k)) ?_ ?_
    · intro P Q h k; rw [add_mul]; exact add _ _ h k
    · intro P m h l
      exact hom _ _ (h.cube i j k) (l.mul (cube_degree u v i j k))

theorem Edge.component (u : Fin r → ℕ) (v : Fin 2 → ℕ) {P : EP r} (m : ℕ) (h : Edge d P) :
    Edge d (weightedHomogeneousComponent (edgeWeight u v) m P) := by
  refine h.pieces u v (fun P => Edge d (weightedHomogeneousComponent (edgeWeight u v) m P)) ?_ ?_
  · intro P Q h k; rw [map_add]; exact h.add k
  · intro P l h k
    by_cases he : m = l
    · rw [he,k.weightedHomogeneousComponent_same]; exact h
    · rw [k.weightedHomogeneousComponent_ne _ he]; exact .zero _

theorem Edge.residual (d : ℕ) (P : EP r) :
    ∃ Q : EP r, Edge d (P-Q) ∧ ∀ R, Edge d R → form Q R = 0 := by
  refine residual_of_pred (Edge d) (.zero _) Edge.add (fun a _ h => h.smul a) ?_ P
  intro m Q h
  have he : (fun _ : EV r => 1 : EV r → ℕ) = edgeWeight (fun _ => 1) (fun _ => 1) := by
    funext i; rcases i with _ | (_ | _) <;> rfl
  rw [he]
  exact h.component _ _ _

def edgeLinear (L : Fin r → Fin s → ℂ) : EV r → EV s → ℂ
  | .inl i, .inl j => L i j
  | .inr (.inl i), .inr (.inl j) => L i j
  | .inr (.inr i), .inr (.inr j) => if i = j then 1 else 0
  | _, _ => 0

def transform (L : Fin r → Fin s → ℂ) : EP r →ₐ[ℂ] EP s := linearSub (edgeLinear L)

@[simp] theorem transform_x (L : Fin r → Fin s → ℂ) (i : Fin r) :
    transform L (x i) = ∑ j, C (L i j) * x j := by
  simp [transform, x, Fintype.sum_sum_type, edgeLinear, Algebra.smul_def, algebraMap_eq]

@[simp] theorem transform_y (L : Fin r → Fin s → ℂ) (i : Fin r) :
    transform L (y i) = ∑ j, C (L i j) * y j := by
  simp [transform, y, Fintype.sum_sum_type, edgeLinear, Algebra.smul_def, algebraMap_eq]

@[simp] theorem transform_z (L : Fin r → Fin s → ℂ) (i : Fin 2) :
    transform L (z r i) = z s i := by
  simp [transform,z,Fintype.sum_sum_type,edgeLinear,ite_smul]

theorem transform_adjoint (L : Fin r → Fin s → ℂ) (P : EP r) (Q : EP s) :
    form (transform L P) Q = form P (transform (fun i j => conj (L j i)) Q) := by
  have he : (fun t a => conj (edgeLinear L a t)) =
      edgeLinear (fun i j => conj (L j i)) := by
    funext t a
    rcases t with i|(i|i) <;> rcases a with j|(j|j) <;> simp [edgeLinear,eq_comm]
  rw [transform,adjoint,he]; rfl

theorem transform_wedge (L : Fin r → Fin s → ℂ) (i j : Fin r) :
    transform L (wedge i j) = ∑ b, ∑ a, C (L i a) * C (L j b) * wedge a b := by
  simp only [wedge,map_sub,map_mul,transform_x,transform_y,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem transform_cube (L : Fin r → Fin s → ℂ) (i j k : Fin r) :
    transform L (cube i j k) = ∑ c, ∑ b, ∑ a,
      C (L i a) * C (L j b) * C (L k c) * cube a b c := by
  simp only [cube,map_sub,map_mul,transform_x,transform_y,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem Edge.transform (L : Fin r → Fin s → ℂ) {P : EP r} (h : Edge d P) :
    Edge d (Three.transform L P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | base => exact .base _
  | add _ _ h k => rw [map_add]; exact h.add k
  | wedge i j _ h =>
    rw [map_mul,transform_wedge]
    refine h.mul (Edge.sum fun a _ => Edge.sum fun b _ => (Edge.of_wedge b a).coeff _)
  | cube i j k _ h =>
    rw [map_mul,transform_cube]
    refine h.mul (Edge.sum fun a _ => Edge.sum fun b _ => Edge.sum fun c _ =>
      (Edge.of_cube c b a).coeff _)

end IsoComm.Three
