import Proof.RowKoszul
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Projecting products of determinants to auxiliary degree one

Homogeneous decomposition in the auxiliary rows preserves products of
decorated determinants. The projection to multidegree (1,…,1) is linear
over all ordered eigenvalue variables.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial Matrix

variable {n r q d : ℕ}

def auxWeight (n r q : ℕ) (s : VarsR n (r+q)) : Fin q → ℕ :=
  fun i => rowWeight (Fin.natAdd r i) s

def auxEntry (i : Fin (r+q)) : Fin q → ℕ :=
  fun k => if i = Fin.natAdd r k then 1 else 0

lemma aux_weight (m : VarsR n (r+q) →₀ ℕ) (i : Fin q) :
    Finsupp.weight (auxWeight n r q) m i = Finsupp.weight (rowWeight (Fin.natAdd r i)) m := by
  rw [Finsupp.weight_eq_sum, Finset.sum_apply, Finsupp.weight_eq_sum]
  rfl

lemma aux_eigen (z : Fin n ⊕ Fin n) :
    IsWeightedHomogeneous (auxWeight n r q) (X (.inr z) : PolyR n (r+q)) 0 :=
  isWeightedHomogeneous_X ℂ _ _

lemma aux_coeff (a : Coeff n) :
    IsWeightedHomogeneous (auxWeight n r q) (includeCoeff (r+q) a) 0 := by
  induction a using MvPolynomial.induction_on with
  | C a => rw [includeCoeff, rename_C]; exact isWeightedHomogeneous_C _ _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ z hp =>
    rw [map_mul, includeCoeff, rename_X]
    simpa only [add_zero] using! hp.mul (aux_eigen z)

lemma aux_det (rows : Fin n → Fin (r+q)) (a b : Fin n → ℕ) :
    IsWeightedHomogeneous (auxWeight n r q) (detTerm rows a b)
      (∑ i, auxEntry (r := r) (q := q) (rows i)) := by
  rw [detTerm, det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have h : IsWeightedHomogeneous (auxWeight n r q)
      (∏ j, v (rows (σ j)) j * x j ^ a (σ j) * y j ^ b (σ j))
      (∑ i, auxEntry (r := r) (q := q) (rows i)) := by
    rw [← Equiv.sum_comp σ (fun i => auxEntry (r := r) (q := q) (rows i))]
    refine IsWeightedHomogeneous.prod _ _ _ (fun j _ => ?_)
    have hv : IsWeightedHomogeneous (auxWeight n r q) (v (rows (σ j)) j)
        (auxEntry (r := r) (q := q) (rows (σ j))) := isWeightedHomogeneous_X ℂ _ _
    simpa only [smul_zero, add_zero] using!
      (hv.mul ((aux_eigen (.inl j)).pow (a (σ j)))).mul ((aux_eigen (.inr j)).pow (b (σ j)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs, Units.val_one, Int.cast_one, one_mul, of_apply] using! h
  · simpa only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      of_apply] using! h.neg

/-- A sum of products each already homogeneous in the auxiliary variables. -/
inductive Components (n r q d : ℕ) : PolyR n (r+q) → Prop
  | pure {P : PolyR n (r+q)} {w : Fin q → ℕ} :
    Generated d P → IsWeightedHomogeneous (auxWeight n r q) P w → Components n r q d P
  | add {P Q : PolyR n (r+q)} :
    Components n r q d P → Components n r q d Q → Components n r q d (P+Q)

lemma Components.mul {P Q : PolyR n (r+q)} {w : Fin q → ℕ} {e : ℕ}
    (h : Components n r q d P) (hg : Generated e Q)
    (hw : IsWeightedHomogeneous (auxWeight n r q) Q w) : Components n r q (d+e) (P*Q) := by
  induction h with
  | pure hp ht => exact .pure (hp.mul hg) (ht.mul hw)
  | add _ _ hp hq => rw [add_mul]; exact hp.add hq

lemma components {P : PolyR n (r+q)} (h : Generated d P) : Components n r q d P := by
  induction h with
  | zero => exact .pure (.zero _) (isWeightedHomogeneous_zero ℂ _ 0)
  | const => exact .pure (.const _) (isWeightedHomogeneous_C _ _)
  | add _ _ hp hq => exact hp.add hq
  | x i _ hp => exact hp.mul (.varX i) (aux_eigen _)
  | y i _ hp => exact hp.mul (.varY i) (aux_eigen _)
  | det rows a b _ hp => exact hp.mul (.term rows a b) (aux_det rows a b)

lemma generated_component {P : PolyR n (r+q)} (h : Generated d P) (w : Fin q → ℕ) :
    Generated d (weightedHomogeneousComponent (auxWeight n r q) w P) := by
  have hh := components (r := r) (q := q) h
  clear h
  induction hh with
  | @pure P u hp hu =>
    by_cases he : w = u
    · rw [he, hu.weightedHomogeneousComponent_same]; exact hp
    · rw [hu.weightedHomogeneousComponent_ne _ he]; exact .zero _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq

/-- Extract multidegree one in all new rows. -/
def project (n r q : ℕ) : PolyR n (r+q) →ₗ[Coeff n] PolyR n (r+q) where
  toFun := weightedHomogeneousComponent (auxWeight n r q) 1
  map_add' := map_add _
  map_smul' a P := by
    change weightedHomogeneousComponent (auxWeight n r q) 1 (a • P) =
      a • weightedHomogeneousComponent (auxWeight n r q) 1 P
    rw [smul_eq, smul_eq, mul_comm, mul_comm (includeCoeff _ _),
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (aux_coeff (r := r) (q := q) a)
        (show (0 : Fin q → ℕ) ≤ 1 from bot_le), tsub_zero]

lemma project_generated {P : PolyR n (r+q)} (h : Generated d P) :
    Generated d (project n r q P) := generated_component h _

lemma is_linear_iff (P : PolyR n (r+q)) :
    IsWeightedHomogeneous (auxWeight n r q) P 1 ↔
      ∀ i : Fin q, subst (double (Fin.natAdd r i)) P = P + P := by
  constructor
  · intro h i
    apply MvPolynomial.ext
    intro m
    rw [double_coeff, ← aux_weight, AddMonoidAlgebra.coeff_add, _root_.add_apply]
    by_cases hm : P.coeff m = 0
    · simp [hm]
    · rw [h hm, Pi.one_apply, pow_one, two_mul]
  · intro h m hm
    funext i
    rw [aux_weight, weight_sum]
    exact row_degree hm _ (h i)

lemma project_linear (P : PolyR n (r+q)) (i : Fin q) :
    subst (double (Fin.natAdd r i)) (project n r q P) = project n r q P + project n r q P :=
  (is_linear_iff _).mp (weightedHomogeneousComponent_isWeightedHomogeneous _ _) i

lemma project_fixed {P : PolyR n (r+q)}
    (h : ∀ i : Fin q, subst (double (Fin.natAdd r i)) P = P + P) : project n r q P = P :=
  ((is_linear_iff P).mpr h).weightedHomogeneousComponent_same

end IsoComm.Chart.Row
