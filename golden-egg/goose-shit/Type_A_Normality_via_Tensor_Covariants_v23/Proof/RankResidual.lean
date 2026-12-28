import Proof.Highest

/-!
# The shape of a degree-one obstruction in corank one

Vanishing after all substitutions through one fewer row forces positive degree
in every row. In degree one with one more column than rows there is precisely
one row of degree two.
-/

noncomputable section
namespace IsoComm.Chart.FischerRows
open MvPolynomial Matrix Fischer Three

variable {n r d : ℕ} {P : PolyR n (r+1)}

theorem Residual.act_zero (h : Residual d P) (hi : Interpolation n r d)
    (L : Fin (r+1) → Fin r → ℂ) : FischerRows.act L P = 0 := by
  apply definite
  rw [act_adjoint]
  exact h.orth _ (act_generated _ (hi _ (act_weight L h.column) (act_pair L h.pair)))

theorem Residual.act_singular (h : Residual d P) (hi : Interpolation n r d)
    (M : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (hm : M.det = 0) : FischerRows.act (fun i j => M i j) P = 0 := by
  obtain ⟨L,B,rfl⟩ := singular_factor _ hm
  apply MvPolynomial.funext
  intro v
  let A := Matrix.of fun a k => v (.inl (a,k))
  let z := fun u => v (.inr u)
  have hv : values A z = v := by
    funext s; rcases s with ⟨a,k⟩|u <;> rfl
  rw [map_zero,← hv,eval_act]
  change eval (values ((Matrix.of L * B) * A) z) P = 0
  rw [Matrix.mul_assoc,← eval_act,h.act_zero hi,map_zero]

theorem Residual.repeated (h : Residual d P) (hi : Interpolation n r d)
    (g : Matrix (Fin (r+1)) (Fin n) ℂ) (z : Fin n ⊕ Fin n → ℂ)
    {i k : Fin (r+1)} (hik : i ≠ k) (he : g i = g k) :
    eval (values g z) P = 0 := by
  let f (a) := if a = i then k else a
  let M := Matrix.of fun a b => if f a = b then (1 : ℂ) else 0
  have hs : M.det = 0 := Matrix.det_zero_of_row_eq hik (funext fun b => by simp [M,f,hik.symm])
  have hg : Matrix.of (fun a b => M a b) * g = g := by
    ext a j
    by_cases ha : a = i
    · simp [Matrix.mul_apply,M,f,ha,ite_mul,he]
    · simp [Matrix.mul_apply,M,f,ha,ite_mul]
  rw [← hg, ← eval_act, h.act_singular hi M hs, map_zero]

theorem Residual.row_pos (h : Residual d P) (hi : Interpolation n r d)
    (hp : P ≠ 0) (i : Fin (r+1)) {k : ℕ}
    (hk : IsWeightedHomogeneous (Row.rowWeight i) P k) : 0 < k := by
  by_contra! hle
  obtain rfl := Nat.eq_zero_of_le_zero hle
  let M := Matrix.of fun a b => if a = i then (0 : ℂ) else if a = b then 1 else 0
  have hs : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (by simp [M])
  apply hp
  rw [← h.act_singular hi M hs]
  refine map_fixed_zero_weight (AlgHom.id ℂ _) (FischerRows.act (fun i j => M i j)) hk ?_
  rintro (⟨a,j⟩|s) hu
  · have ha : a ≠ i := by simpa [Row.rowWeight] using hu
    rw [act_entry]
    simp [M,ha,apply_ite C,ite_mul]
  · rw [act_eig]; rfl

theorem Highest.degrees {P : PolyR (n+2) (n+1)} (h : Highest 1 P)
    (hi : Interpolation (n+2) n 1) :
    ∃ c : Fin (n+1), ∀ a, IsWeightedHomogeneous (Row.rowWeight a) P
      (if a = c then 2 else 1) := by
  choose k hk using h.row_homogeneous
  have hpos (a) := h.toResidual.row_pos hi h.ne a (hk a)
  obtain ⟨m,hm⟩ := support_nonempty.mpr h.ne
  have hs : ∑ a, k a = n + 2 := by
    have he (a) : k a = ∑ j, m (.inl (a,j)) := by
      rw [← Row.weight_sum,hk a (mem_support_iff.mp hm)]
    simp_rw [he]
    rw [Finset.sum_comm]
    have hv (j) := congrFun (h.column (mem_support_iff.mp hm)) j
    simp_rw [weight_apply] at hv
    simp [hv]
  have he : ∑ a, (k a - 1) = 1 := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun a _ => hpos a),hs]
    simp
  obtain ⟨c,hc⟩ := Row.choose_one he
  refine ⟨c,fun a => ?_⟩
  have ha : (if a = c then 2 else 1) = k a := by
    specialize hc a
    have := hpos a
    split_ifs at * <;> omega
  rw [ha]; exact hk a

end IsoComm.Chart.FischerRows
