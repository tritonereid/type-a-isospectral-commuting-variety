import Proof.V19DepthMarked
import Proof.V19DepthPlaneY

/-!
# The bounded and unbounded alternant ideals agree

For each coordinate we divide by its monic characteristic polynomial.
Multilinearity in the rows then reduces every alternant to minors indexed
by the finite monomial box used in the Hilbert charts.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Alternant
variable {m : ℕ} {A : Type*} [CommRing A]

open Polynomial in
theorem reduce_power [Nontrivial A] (x : Fin m → A) (d : ℕ) :
    ∃ c : Fin m → A, ∀ i, x i ^ d = ∑ k : Fin m, c k * x i ^ k.val := by
  let q : A[X] := ∏ j, (X - C (x j))
  let p := X^d %ₘ q
  refine ⟨fun k => p.coeff k.val,fun i => ?_⟩
  have hq : q.natDegree = m := by
    simp [q,natDegree_finsetProd_X_sub_C_eq_card]
  have h1 : q ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hq
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hq.symm
  have hp : p.natDegree < m := by
    rw [← hq]
    exact natDegree_modByMonic_lt _ (monic_prod_X_sub_C x _) h1
  have hz : eval (x i) q = 0 := by
    unfold q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * x i ^ j),← eval_eq_sum_range' hp]
  simp [p,modByMonic_eq_sub_mul_div,hz]

def det (x y : Fin m → A) (a b : Fin m → ℕ) : A :=
  (Matrix.of fun i j => x j ^ a i * y j ^ b i).det

def minor (x y : Fin m → A) (u : Box m) : A :=
  det x y (fun i => (u i).1.val) (fun i => (u i).2.val)

def alt (x y : Fin m → A) : Ideal A := Ideal.span (Set.range (minor x y))

theorem minor_mem (x y : Fin m → A) (u : Box m) : minor x y u ∈ alt x y :=
  Ideal.subset_span ⟨u,rfl⟩

theorem det_mem [Nontrivial A] (x y : Fin m → A) (a b : Fin m → ℕ) :
    det x y a b ∈ alt x y := by
  choose c hc using fun i => reduce_power x (a i)
  choose d hd using fun i => reduce_power y (b i)
  let w := fun i (k : Fin m × Fin m) => c i k.1 * d i k.2
  let M := fun (i : Fin m) (k : Fin m × Fin m) (j : Fin m) =>
    w i k * (x j ^ k.1.val * y j ^ k.2.val)
  have he (i j : Fin m) : x j ^ a i * y j ^ b i = ∑ k, M i k j := by
    rw [hc i j,hd i j,Finset.sum_mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact mul_mul_mul_comm _ _ _ _
  unfold det
  simp_rw [he]
  rw [Chart.det_of_sum M]
  refine Ideal.sum_mem _ fun f _ => ?_
  rw [show (Matrix.of fun i j => M i (f i) j).det =
    (∏ i, w i (f i)) * minor x y f from Matrix.det_mul_column
      (fun i => w i (f i)) (Matrix.of fun i j => x j ^ (f i).1.val * y j ^ (f i).2.val)]
  exact Ideal.mul_mem_left _ _ (minor_mem x y f)

end IsoComm.V19.Hilb.Alternant
