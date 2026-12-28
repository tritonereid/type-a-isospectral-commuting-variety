import Proof.Domain
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Products of decorated determinants

The row count is independent of the number of columns. This permits the
addition of auxiliary rows during determinant identities.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

abbrev VarsR (n r : ℕ) := (Fin r × Fin n) ⊕ (Fin n ⊕ Fin n)
abbrev PolyR (n r : ℕ) := MvPolynomial (VarsR n r) ℂ

def columnWeight (n r : ℕ) : VarsR n r → Fin n → ℕ
  | .inl (_,j) => Pi.single j 1
  | .inr _ => 0

variable {n r : ℕ}

def detTerm (rows : Fin n → Fin r) (a b : Fin n → ℕ) : PolyR n r :=
  Matrix.det (Matrix.of fun i j =>
    (X (.inl (rows i,j)) : PolyR n r) * X (.inr (.inl j)) ^ a i *
      X (.inr (.inr j)) ^ b i)

/-- Finite sums of products of d decorated determinants with polynomial
coefficients in all ordered eigenvalues. -/
inductive Generated : ℕ → PolyR n r → Prop
  | zero (d : ℕ) : Generated d 0
  | const (c : ℂ) : Generated 0 (C c)
  | add {d : ℕ} {P Q : PolyR n r} : Generated d P → Generated d Q → Generated d (P + Q)
  | x {d : ℕ} {P : PolyR n r} (i : Fin n) :
    Generated d P → Generated d (P * X (.inr (.inl i)))
  | y {d : ℕ} {P : PolyR n r} (i : Fin n) :
    Generated d P → Generated d (P * X (.inr (.inr i)))
  | det {d : ℕ} {P : PolyR n r} (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    Generated d P → Generated (d+1) (P * detTerm rows a b)

namespace Generated

variable {d e : ℕ} {P Q : PolyR n r}

theorem one : Generated (n := n) (r := r) 0 1 := by simpa using
  (const (n := n) (r := r) 1)

theorem varX (j : Fin n) : Generated (r := r) 0 (X (.inr (.inl j))) := by
  simpa using x j (one (r := r))

theorem varY (j : Fin n) : Generated (r := r) 0 (X (.inr (.inr j))) := by
  simpa using y j (one (r := r))

theorem term (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    Generated 1 (detTerm rows a b) := by
  simpa using det rows a b one

theorem mul (hP : Generated d P) (hQ : Generated e Q) : Generated (d+e) (P*Q) := by
  induction hQ with
  | zero e => rw [mul_zero]; exact zero _
  | const c =>
    rw [Nat.add_zero]
    induction hP with
    | zero d => rw [zero_mul]; exact zero _
    | const c' => rw [← map_mul]; exact const _
    | add _ _ h k => rw [add_mul]; exact h.add k
    | x i _ h => rw [mul_right_comm]; exact h.x i
    | y i _ h => rw [mul_right_comm]; exact h.y i
    | det rows a b _ h => rw [mul_right_comm]; exact h.det rows a b
  | add _ _ h k => rw [mul_add]; exact h.add k
  | x i _ h => rw [← mul_assoc]; exact h.x i
  | y i _ h => rw [← mul_assoc]; exact h.y i
  | det rows a b _ h => rw [← mul_assoc]; exact h.det rows a b

theorem smul (c : ℂ) (hP : Generated d P) : Generated d (c • P) := by
  simpa [Algebra.smul_def] using (const c).mul hP

theorem neg (hP : Generated d P) : Generated d (-P) := by
  simpa using hP.smul (-1)

theorem sub (hP : Generated d P) (hQ : Generated d Q) : Generated d (P-Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → PolyR n r}
    (h : ∀ i ∈ s, Generated d (f i)) : Generated d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} {s : Finset ι} {f : ι → PolyR n r} {k : ι → ℕ}
    (h : ∀ i ∈ s, Generated (k i) (f i)) : Generated (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

theorem prod_zero {ι : Type*} {s : Finset ι} {f : ι → PolyR n r}
    (h : ∀ i ∈ s, Generated 0 (f i)) : Generated 0 (∏ i ∈ s, f i) := by
  simpa using prod (k := fun _ => 0) h

theorem pow (k : ℕ) (hP : Generated d P) : Generated (k * d) (P ^ k) := by
  induction k with
  | zero => rw [zero_mul, pow_zero]; exact one
  | succ k hk => rw [Nat.succ_mul, pow_succ]; exact hk.mul hP

theorem pow_zero (k : ℕ) (hP : Generated 0 P) : Generated 0 (P ^ k) := by
  simpa using hP.pow k

end Generated

/-- The determinant of a matrix whose rows are arbitrary finite sums can be
expanded using independent choices of a summand for each row. -/
theorem det_of_sum {R : Type*} [CommRing R] {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (M : ∀ i, ι i → Fin n → R) :
    (Matrix.of fun i j => ∑ k, M i k j).det =
    ∑ f : ∀ i, ι i, (Matrix.of fun i j => M i (f i) j).det := by
  simp_rw [← Finset.sum_apply]
  exact MultilinearMap.map_sum Matrix.detRowAlternating.toMultilinearMap M

/-- Polynomial combinations of rows, with eigenvalue-polynomial coefficients
independent of the column and with monomials in the local eigenvalue pair, give
one decorated determinant in the generated subspace. -/
theorem Generated.det_sum {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (rows : ∀ i, ι i → Fin r) (a b : ∀ i, ι i → ℕ) (c : ∀ i, ι i → PolyR n r)
    (hc : ∀ i k, Generated 0 (c i k)) :
    Generated 1 (Matrix.of fun i j => ∑ k,
      c i k * (X (.inl (rows i k,j)) * X (.inr (.inl j)) ^ a i k *
        X (.inr (.inr j)) ^ b i k)).det := by
  let t : ∀ i, ι i → Fin n → PolyR n r := fun i k j => c i k *
      (X (.inl (rows i k,j)) * X (.inr (.inl j)) ^ a i k * X (.inr (.inr j)) ^ b i k)
  rw [det_of_sum t]
  apply Generated.sum
  intro f _
  let M : Matrix (Fin n) (Fin n) (PolyR n r) := Matrix.of fun i j =>
    (X (.inl (rows i (f i),j)) : PolyR n r) * X (.inr (.inl j)) ^ a i (f i) *
      X (.inr (.inr j)) ^ b i (f i)
  change Generated 1 (Matrix.of fun i j => c i (f i) * M i j).det
  rw [Matrix.det_mul_column (fun i => c i (f i)) M]
  exact (Generated.prod_zero fun i _ => hc i (f i)).mul
    (Generated.term (fun i => rows i (f i)) (fun i => a i (f i)) (fun i => b i (f i)))

end IsoComm.Chart
