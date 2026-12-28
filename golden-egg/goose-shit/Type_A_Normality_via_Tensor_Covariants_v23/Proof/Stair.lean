import Proof.PairLift

/-!
# Step assignments for products of determinants

A bijection indexes the steps by a layer and a colour. A family of
permutations changes the column assigned to each step within its layer.
The resulting x-exponents add the contributions received by each column.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open Equiv MvPolynomial

abbrev Assign (n d : ℕ) := Fin d → Perm (Fin n)

variable {n d m : ℕ}

def color (e : Fin d × Fin n ≃ Fin m) (σ : Assign n d) (t : Fin m) : Fin n :=
  σ (e.symm t).1 (e.symm t).2

def height (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ) (σ : Assign n d) (j : Fin n) : ℕ :=
  ∑ l, k (e (l,(σ l).symm j))

def factor (B : Fin m → Finset (Fin n)) (g : Fin m → Fin n) : MvPolynomial (Fin n) ℂ :=
  ∏ t, ∏ j ∈ B t, (X (g t) - X j)

def mon (g : Fin m → Fin n) (x : Fin n → ℕ) : PolyR n m :=
  (∏ t, X (gVar t (g t))) * ∏ i, X (xVar i) ^ x i

def sign (σ : Assign n d) : ℂ := ∏ l, (((σ l).sign : ℤ) : ℂ)

@[simp] theorem color_apply (e : Fin d × Fin n ≃ Fin m) (σ : Assign n d)
    (l : Fin d) (i : Fin n) : color e σ (e (l,i)) = σ l i := by
  simp [color]

@[simp] theorem sign_one : sign (1 : Assign n d) = 1 := by simp [sign]

theorem color_injective (e : Fin d × Fin n ≃ Fin m) : Function.Injective (color e) := by
  intro σ τ h
  funext l
  apply Equiv.ext
  intro i
  simpa only [color_apply] using congrFun h (e (l,i))

theorem factor_eq_zero {B : Fin m → Finset (Fin n)} {g : Fin m → Fin n} {t : Fin m}
    (h : g t ∈ B t) : factor B g = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ t) (Finset.prod_eq_zero h (sub_self _))

end IsoComm.Chart.Stair
