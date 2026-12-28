import Proof.TracePairing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# The trace pairing bound

If a family of tangent directions is detected by the two matrix derivatives,
and each first derivative in the kernel of the second annihilates every
second derivative for the trace pairing, its dimension is at most n².
The power sums detect the derivatives of the eigenvalues even at repeated
roots for derivations of a characteristic-zero field.
-/

noncomputable section

open Matrix Module
namespace IsoComm.Tangent

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

def traceFunctional : Mat n L →ₗ[L] Dual L (Mat n L) where
  toFun X := {
    toFun Y := (X * Y).trace
    map_add' Y Z := by rw [mul_add, trace_add]
    map_smul' a Y := by rw [Matrix.mul_smul, trace_smul]; rfl }
  map_add' X Y := by
    ext Z
    change ((X + Y) * Z).trace = (X * Z).trace + (Y * Z).trace
    rw [add_mul, trace_add]
  map_smul' a X := by
    ext Z
    change ((a • X) * Z).trace = a • (X * Z).trace
    rw [Matrix.smul_mul, trace_smul]

/-- A dimension estimate from the nondegenerate trace pairing. -/
theorem rank_of_trace_pairing [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (X Y : V →ₗ[L] Mat n L)
    (hsep : ∀ v, Y v = 0 → X v = 0 → v = 0)
    (htr : ∀ v w, Y v = 0 → (X v * Y w).trace = 0) :
    finrank L V ≤ n * n := by
  let I := LinearMap.range Y
  let J := LinearMap.ker Y
  let f : J →ₗ[L] I.dualAnnihilator :=
    LinearMap.codRestrict _ ((traceFunctional.comp X).comp J.subtype) <| by
      intro v
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨w,rfl⟩
      exact htr v.val w v.property
  have hf : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hsep _ (J.sub_mem v.property w.property)
    rw [map_sub, sub_eq_zero, Matrix.ext_iff_trace_mul_right]
    intro Z
    have he' : traceFunctional (X v.val) = traceFunctional (X w.val) := congrArg Subtype.val he
    exact DFunLike.congr_fun he' Z
  calc
    finrank L V = finrank L I + finrank L J := Y.finrank_range_add_finrank_ker.symm
    _ ≤ finrank L I + finrank L I.dualAnnihilator :=
      Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hf) _
    _ = finrank L (Mat n L) := Subspace.finrank_add_finrank_dualAnnihilator_eq I
    _ = n * n := by simp [Mat, finrank_matrix]

lemma moments_factor (a v : Fin n → L) (h : ∀ m : ℕ, ∑ j, a j ^ m * v j = 0)
    (s : Finset L) (m : ℕ) :
    ∑ j, a j ^ m * ((∏ t ∈ s, (a j - t)) * v j) = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using h m
  | @insert b s hb ih =>
    calc
      _ = (∑ j, a j ^ (m + 1) * ((∏ t ∈ s, (a j - t)) * v j)) -
          b * (∑ j, a j ^ m * ((∏ t ∈ s, (a j - t)) * v j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.prod_insert hb]
        ring
      _ = 0 := by rw [ih, ih, mul_zero, sub_zero]

/-- Vanishing moments with constant weights on each fiber force all weights
to be zero. In characteristic zero the multiplicities are nonzero. -/
lemma moments_zero [CharZero L] (a v : Fin n → L)
    (hsame : ∀ i j, a i = a j → v i = v j)
    (h : ∀ m : ℕ, ∑ j, a j ^ m * v j = 0) (i : Fin n) : v i = 0 := by
  classical
  let s := (Finset.univ.image a).erase (a i)
  let p := fun x => ∏ t ∈ s, (x - t)
  let u := Finset.univ.filter (fun j => a j = a i)
  have hp : p (a i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp ht).1)
  have hcard : 0 < u.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rfl⟩⟩
  have hu : (u.card : L) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hv : (u.card : L) * (p (a i) * v i) = 0 := by
    calc
      _ = ∑ _j ∈ u, p (a i) * v i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j, a j ^ 0 * (p (a j) * v j) := by
        unfold u
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : a j = a i
        · simp [he, hsame j i he]
        · have hj : a j ∈ s := Finset.mem_erase.mpr
            ⟨he, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
          have hpj : p (a j) = 0 := Finset.prod_eq_zero hj (sub_self _)
          simp [he, hpj]
      _ = 0 := moments_factor a v h s 0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hu)).resolve_left hp

lemma deriv_pow_const (D : Derivation K L L) (X : Mat n L) (hX : X.map D = 0) (m : ℕ) :
    (X ^ m).map D = 0 := by
  induction m with
  | zero =>
    rw [pow_zero]
    simpa using (deriv_scalar (n := n) D 1 (by simp))
  | succ m ih =>
    rw [pow_succ, deriv_mul_self, ih, hX, zero_mul, mul_zero, add_zero]

theorem eig_deriv_zero [CharZero L] (D : Derivation K L L) (X : Mat n L) (a : Fin n → L)
    (hX : X.map D = 0) (htr : ∀ m : ℕ, (X ^ m).trace = ∑ i, a i ^ m)
    (i : Fin n) : D (a i) = 0 := by
  apply moments_zero a (fun j => D (a j)) (fun _ _ e => congrArg D e) _ i
  intro m
  have he := congrArg D (htr (m+1))
  rw [AddMonoidHom.map_trace, deriv_pow_const D X hX, trace_zero, map_sum] at he
  simp only [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
    ← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end IsoComm.Tangent
