import Proof.Restrict

/-!
# Tensor restriction and collision constraints

The diagonal value of an equivariant tensor commutes with the tensor powers
of the stabilizer. In particular its matrix entries preserve multiplicities.
In degree one, the diagonal value is diagonal, and the two diagonal entries
agree wherever the corresponding ordered points coincide.
-/

noncomputable section
open Matrix
namespace IsoComm
namespace Cov

variable {n m : ℕ} {k : Type*} [CommRing k]

theorem power_mul (M N : Mat n k) (m : ℕ) :
    power (M * N) m = power M m * power N m := by
  induction m with
  | zero =>
    ext v w
    simp [Matrix.mul_apply]
  | succ m ih => rw [power_succ 0, power_succ 0 M, power_succ 0 N, insertAt_mul, ih]

theorem power_diag (d : Fin n → k) (m : ℕ) :
    power (Matrix.diagonal d) m = Matrix.diagonal (fun v => ∏ s, d (v s)) := by
  ext v w
  by_cases h : v = w
  · subst w
    simp
  · rw [Matrix.diagonal_apply_ne _ h, power_apply]
    obtain ⟨s,hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.diagonal_apply_ne _ hs)

@[simp] theorem power_one (n m : ℕ) : power (1 : Mat n k) m = 1 := by
  simpa using power_diag (fun _ : Fin n => (1 : k)) m

end Cov
namespace Diag

open Cov
variable {n m : ℕ}
abbrev TensorCov (n m : ℕ) := space (rho n) m

def view (p : Param n) (T : TensorCov n m) : Tensor n m ℂ :=
  (atPoint p).mapMatrix T.val

@[simp] theorem view_apply (p : Param n) (T : TensorCov n m) (v w : Word n m) :
    view p T v w = atPoint p (T.val v w) := rfl

theorem view_action (T : TensorCov n m) (p : Param n) (g : GL (Fin n) ℂ) :
    power g.val m * (atPoint p).mapMatrix ((rho n g).mapMatrix T.val) =
    view p T * power g.val m := by
  have he := congrArg (atPoint p).mapMatrix (T.property g)
  have hp : (atPoint p).mapMatrix
      (power ((algebraMap ℂ (Norm n)).mapMatrix g.val) m) = power g.val m := by
    ext v w
    change atPoint p (power ((algebraMap ℂ (Norm n)).mapMatrix g.val) m v w) = _
    rw [power_base, AlgHom.commutes]
    rfl
  rw [map_mul, map_mul, hp] at he
  exact he

theorem view_injective {T S : TensorCov n m} (h : ∀ p, view p T = view p S) :
    T = S := by
  apply Subtype.ext
  refine Matrix.ext fun v w => ?_
  apply sub_eq_zero.mp
  apply Diag.eq_zero
  intro p g
  have he : (atPoint p).mapMatrix ((rho n g).mapMatrix T.val) =
      (atPoint p).mapMatrix ((rho n g).mapMatrix S.val) := by
    have eq := (view_action T p g).trans ((congrArg (· * power g.val m) (h p)).trans
      (view_action S p g).symm)
    have hh := congrArg (power (g⁻¹).val m * ·) eq
    simpa only [← mul_assoc, ← power_mul, Units.inv_mul, power_one, one_mul] using hh
  rw [map_sub, map_sub, sub_eq_zero]
  exact congrFun (congrFun he v) w

theorem view_commute (T : TensorCov n m) {p : Param n} {g : GL (Fin n) ℂ}
    (h : Stabilizes p g.val) :
    power g.val m * view p T = view p T * power g.val m := by
  have he := view_action T p g
  have hh : (atPoint p).mapMatrix ((rho n g).mapMatrix T.val) = view p T := by
    ext v w
    exact h.fixed (T.val v w)
  rwa [hh] at he

theorem stabilizes_diag (p : Param n) (d : Fin n → ℂ) :
    Stabilizes p (Matrix.diagonal d) := by
  have hd (a : Fin n → ℂ) : Commute (Matrix.diagonal d) (Matrix.diagonal a) := by
    show _ * _ = _ * _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  exact ⟨hd _,hd _⟩

def count (w : Word n m) (i : Fin n) :=
  (Finset.univ.filter (fun s => w s = i)).card

/-- On the diagonal locus, input and output words with a nonzero coefficient
have the same number of occurrences of each basis vector. -/
theorem same_weight (T : TensorCov n m) (p : Param n) (v w : Word n m)
    (hne : view p T v w ≠ 0) (i : Fin n) : count v i = count w i := by
  let d (j : Fin n) : ℂˣ := if j = i then Units.mk0 2 (by norm_num) else 1
  let g := GeneralLinearGroup.diagonal d
  have he := view_commute T (g := g) (stabilizes_diag p fun j => (d j).val)
  have hg : g.val = Matrix.diagonal (fun j => (d j).val) := rfl
  rw [hg, power_diag] at he
  have h := congrFun (congrFun he v) w
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (view p T v w)] at h
  have hcount (u : Word n m) : (∏ s, (d (u s)).val) = (2 : ℂ) ^ count u i := by
    simp only [d, apply_ite Units.val, Units.val_mk0, Units.val_one]
    rw [← Finset.prod_filter, Finset.prod_const]
    rfl
  rw [hcount, hcount] at h
  apply Nat.pow_right_injective (a := 2) le_rfl
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow, Nat.cast_two] using mul_right_cancel₀ hne h

abbrev word (i : Fin n) : Word n 1 := fun _ => i

theorem view_one_diag (T : TensorCov n 1) (p : Param n) (v w : Word n 1)
    (h : v ≠ w) : view p T v w = 0 := by
  by_contra hne
  have hc := same_weight T p v w hne (v 0)
  have hw : w 0 ≠ v 0 := by
    intro he
    exact h (funext fun j => by rw [Subsingleton.elim j 0, he])
  simp [count, Finset.univ_unique, Finset.filter_singleton, hw] at hc

def shear (i j : Fin n) (h : i ≠ j) : GL (Fin n) ℂ :=
  ⟨transvection i j 1, transvection i j (-1),
   by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
   by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

theorem stab_shear {p : Param n} {i j : Fin n} (h : i ≠ j)
    (ha : p.2.1 i = p.2.1 j) (hb : p.2.2 i = p.2.2 j) :
    Stabilizes p (shear i j h).val := by
  have hd (a : Fin n → ℂ) (e : a i = a j) :
      Commute (transvection i j (1 : ℂ)) (Matrix.diagonal a) := by
    show _ * _ = _ * _
    rw [transvection, add_mul, mul_add, one_mul, mul_one]
    congr 1
    ext k l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
    split
    · next hl => rw [← hl.1, ← hl.2, e, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  exact ⟨hd _ ha,hd _ hb⟩

/-- A one-input covariant cannot distinguish two coincident points. -/
theorem collision (T : TensorCov n 1) (p : Param n) (i j : Fin n)
    (ha : p.2.1 i = p.2.1 j) (hb : p.2.2 i = p.2.2 j) :
    view p T (word i) (word i) = view p T (word j) (word j) := by
  by_cases h : i = j
  · rw [h]
  let e := Matrix.reindexRingEquiv ℂ (Equiv.funUnique (Fin 1) (Fin n))
  have he := congrArg e (view_commute T (g := shear i j h) (stab_shear h ha hb))
  have hp : e (power (shear i j h).val 1) = transvection i j 1 := by
    ext k l
    change power (transvection i j (1 : ℂ)) 1 (word k) (word l) = _
    rw [power_apply, Fin.prod_univ_one]
  rw [map_mul, map_mul, hp] at he
  have eq := congrFun (congrFun he i) j
  rw [transvection_mul_apply_same, mul_transvection_apply_same, one_mul, one_mul,
    add_right_inj] at eq
  exact eq.symm

end Diag
end IsoComm
