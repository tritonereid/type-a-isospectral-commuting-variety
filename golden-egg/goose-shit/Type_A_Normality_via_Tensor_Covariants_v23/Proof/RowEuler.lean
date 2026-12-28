import Proof.RowEval

/-!
# Euler homotopy for substitution of an ordinary row

Applying the differential to the exterior product of a polarization gives
the sum of the Euler operator in A and the number of auxiliary arguments on
cycles. This sum acts diagonally on monomials.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial

variable {n r q d : ℕ} {u : Fin q → Fin r} {a : Fin r} {P : PolyR n r}

def nextSlots (u : Fin q → Fin r) : Fin (q+1) → Fin (r+1) :=
  snoc (Fin.castSucc ∘ u) (Fin.last r)

@[simp] lemma next_last (u : Fin q → Fin r) : nextSlots u (Fin.last q) = Fin.last r :=
  snoc_last _ _

@[simp] lemma next_cast (u : Fin q → Fin r) (i : Fin q) :
    nextSlots u i.castSucc = (u i).castSucc := snoc_cast _ _ _

lemma next_natAdd (r q : ℕ) : nextSlots (Fin.natAdd r : Fin q → Fin (r+q)) =
    (Fin.natAdd r : Fin (q+1) → Fin (r+(q+1))) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [next_last, Fin.natAdd_last]
  | cast i => rw [next_cast, Fin.natAdd_castSucc]

/-- Diagonal infinitesimal action on a polynomial row. -/
def euler (a : Fin r) (P : PolyR n r) : PolyR n r := subst (close a) (polar a P)

lemma euler_path (a : Fin r) (P : PolyR n r) :
    euler a P = (aeval (path a v (v a)) P).coeff 1 := by
  have he : (fun i : Fin r => close (n := n) a i.castSucc) = v := by
    funext i j; rw [close_cast]
  have hf : close (n := n) a (Fin.last r) = v a := by funext j; rw [close_last]
  rw [euler, subst_polar, he, hf]

private lemma path_scale (a : Fin r) (s : VarsR n r) :
    path a v (v a) s = Polynomial.C (X s) * (1 + Polynomial.X) ^ (rowWeight a s) := by
  rcases s with ⟨i,j⟩|z
  · by_cases h : i = a <;> simp [path, v, rowWeight, h, mul_add]
  · simp [path, rowWeight]

private lemma path_monomial (a : Fin r) (m : VarsR n r →₀ ℕ) (c : ℂ) :
    aeval (path a v (v a)) (monomial m c) =
      Polynomial.C (monomial m c) * (1 + Polynomial.X) ^ Finsupp.weight (rowWeight a) m := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.algebraMap_apply, algebraMap_eq,
    Finsupp.weight_eq_sum]
  simp only [path_scale, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  simp_rw [mul_comm (m _) (rowWeight a _)]
  rw [map_mul, mul_assoc]

lemma euler_monomial (a : Fin r) (m : VarsR n r →₀ ℕ) (c : ℂ) :
    euler a (monomial m c) = (Finsupp.weight (rowWeight a) m : ℂ) • monomial m c := by
  rw [euler_path, path_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow,
    Nat.choose_one_right, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]

lemma euler_coeff (a : Fin r) (P : PolyR n r) (m : VarsR n r →₀ ℕ) :
    (euler a P).coeff m = (Finsupp.weight (rowWeight a) m : ℂ) * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    have e : euler a (P+Q) = euler a P + euler a Q := by
      simp only [euler_path, map_add, Polynomial.coeff_add]
    rw [e, AddMonoidAlgebra.coeff_add, _root_.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, _root_.add_apply, mul_add]
  | monomial s c =>
    rw [euler_monomial, Algebra.smul_def, algebraMap_eq, coeff_C_mul, coeff_monomial]
    by_cases h : m = s <;> simp [h]

/-- The substitution of A into the alternation of the new directional
derivative gives Euler + q. -/
theorem homotopy (hp : Form d u P) (ha : ∀ i, u i ≠ a)
    (hc : ∀ i, subst (same a (u i)) P = 0) :
    subst (close a) (wedge (Fin.castSucc ∘ u) (Fin.last r) (polar a P)) =
      euler a P + (q : ℂ) • P := by
  rw [wedge, map_sub, map_sum]
  have he (i : Fin q) : subst (close a)
      (subst (exchange ((Fin.castSucc ∘ u) i) (Fin.last r)) (polar a P)) = -P :=
    close_swap_polar a _ (ha i) P (hp.linear i) (hc i)
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, sub_neg_eq_add,
    Nat.cast_smul_eq_nsmul]
  rfl

theorem homotopy_form (hp : Form d u P) (hu : Function.Injective u) (ha : ∀ i, u i ≠ a) :
    Form d (nextSlots u) (wedge (Fin.castSucc ∘ u) (Fin.last r) (polar a P)) :=
  (hp.polar ha).wedge ((Fin.castSucc_injective r).comp hu)
    (fun _ => Fin.castSucc_ne_last _) (polar_last a P)

end IsoComm.Chart.Row
