import Proof.V19CovFiberChart

/-!
# One further dimension drop for each distinct plane point
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped TensorProduct
variable {n m : ℕ}
variable (k : Type*) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
variable (S : Finset (Fin (count n m)))

def op (a b : ℕ) : Derivation k (Ext k S) (Ext k S) :=
  tensorDer k (chartDer S a b)

lemma op_eqn (a b : ℕ) (p : R n m) : op k S a b (eqn k S p) = poly k S (flow n m a b p) := by
  rw [eqn,map_sub,Derivation.map_algebraMap,sub_zero,op,poly_apply,poly_apply,tensorDer_tmul,
    chartDer_poly]

lemma op_initial (a b : ℕ) :
    ∀ z ∈ initial k S, op k S a b z ∈ initial k S := by
  apply cut_stable
  · intro z hz
    rw [Ideal.mem_bot.mp hz,map_zero];exact Ideal.zero_mem _
  · intro j _
    have h : flow n m a b (coord j) = 0 := by
      rcases j with (i|i)|i <;> simp [coord]
    rw [op_eqn,h,map_zero]
    exact Ideal.zero_mem _

def horizontal (i : Fin m) := eqn k S (px n i)

lemma py_mem (i : Fin m) : eqn k S (py n i) ∈ initial k S := by
  have h := cut_mem (⊥ : Ideal (Ext k S)) (fun j => eqn k S (coord j))
    (Finset.mem_univ (Sum.inr i : BI n m))
  rw [coord,bzMap_p] at h
  exact h

lemma op_velocity (a b : ℕ) : velocity (initial k S) (horizontal k S)
    (fun j => algebraMap (R n m) k (px n j) ^ a * algebraMap (R n m) k (py n j) ^ b) := by
  refine ⟨op k S a b,op_initial k S a b,fun j => ?_⟩
  let J := initial k S ⊔ Ideal.span {horizontal k S j}
  have hx : eqn k S (px n j) ∈ J := by
    have hl : Ideal.span {horizontal k S j} ≤ J := le_sup_right
    exact hl (Ideal.subset_span (Set.mem_singleton _))
  have hy : eqn k S (py n j) ∈ J := by
    have hl : initial k S ≤ J := le_sup_left
    exact hl (py_mem k S j)
  unfold eqn at hx hy
  apply Ideal.Quotient.eq.mp
  rw [horizontal,op_eqn,flow_px]
  simp only [map_mul,map_pow]
  exact congrArg₂ (fun u v : Ext k S ⧸ J => u ^ a * v ^ b)
    (Ideal.Quotient.eq.mpr hx) (Ideal.Quotient.eq.mpr hy)

def cuts (T : Finset (Fin m)) := cut (initial k S) (horizontal k S) T

lemma cuts_dim [CharZero k] (T : Finset (Fin m))
    (ht : ∀ i ∈ T, ∀ j ∈ T, j ≠ i →
      algebraMap (R n m) k (px n i) ≠ algebraMap (R n m) k (px n j) ∨
      algebraMap (R n m) k (py n i) ≠ algebraMap (R n m) k (py n j)) :
    ringKrullDim (Ext k S ⧸ cuts k S T) + T.card ≤ (m : WithBot ℕ∞) := by
  obtain ⟨hN,hd⟩ := chart_dim k S
  have h := velocity_dim (initial k S) (horizontal k S)
    (fun j => algebraMap (R n m) k (px n j)) (fun j => algebraMap (R n m) k (py n j))
    (op_velocity k S) T ht
  apply dim_cancel (n+n+m)
  refine (add_le_add_left h _).trans ((initial_dim k S).trans (hd.trans ?_))
  rw [← Nat.cast_add,show n+n+(m+m) = m+(n+n+m) from by omega]

end IsoComm.V19.Hilb.Fiber
