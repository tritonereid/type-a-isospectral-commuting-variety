import Proof.YShift
import Proof.ColorPart

/-!
# A cut on two columns of a determinant numerator

The triangular substitution moves the first column below the cut and the
second above it. At the cut itself both entries have the same image. The
x-variable of the second column is moved as well. Each y-variable is a
separate colour because the y-shift has already been made.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Pivot

variable {n r : ℕ} (i j : Fin n) (c : Fin r)

def colour : VarsR n r → VarsR n r
  | .inl (a,k) => gVar a (if k = j then i else k)
  | .inr (.inl k) => xVar (if k = j then i else k)
  | .inr (.inr k) => yVar k

def marked : VarsR n r → Bool
  | .inl (a,k) => decide ((a < c ∧ k = i) ∨ (c < a ∧ k = j))
  | .inr (.inl k) => decide (k = j)
  | .inr (.inr _) => false

def base : VarsR n r → VarsR n r
  | .inl (a,k) => gVar a (if a < c then if k = i then j else k
      else if k = j then i else k)
  | .inr (.inl k) => xVar (if k = j then i else k)
  | .inr (.inr k) => yVar k

def cut (h : i ≠ j) : TwoColumn.Change (VarsR n r) (VarsR n r) where
  marked := marked i j c
  base := base i j c
  colour := colour i j
  same := by
    rintro (⟨a,k⟩|k|k)
    · by_cases e : k = i <;> by_cases f : k = j <;> by_cases g : a < c <;>
        simp [colour,base,gVar,e,f,g,h,h.symm]
    · by_cases e : k = j <;> simp [colour,base,xVar,e,h]
    · rfl
  unmarked := by
    rintro (⟨a,k⟩|k|k)
    · by_cases e : k = i <;> by_cases f : k = j <;> by_cases g : a < c <;>
        simp [marked,base,gVar,e,f,g,h,h.symm] <;> omega
    · by_cases e : k = j <;> simp [marked,base,xVar,e,h]
    · rfl

def weight : VarsR n r → ℕ
  | .inl (a,k) => (if k = i then if a < c then 1 else 0 else 0) +
      (if k = j then if c < a then 1 else 0 else 0)
  | .inr (.inl k) => if k = j then 1 else 0
  | .inr (.inr k) => if k = j then 1 else 0

abbrev Exp (n r : ℕ) := VarsR n r →₀ ℕ

section Fibres
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private lemma unique_fibre (f : σ → σ) (m : σ →₀ ℕ) (s : σ)
    (h : ∀ t, s = f t ↔ t = s) : m.mapDomain f s = m s := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.single_apply, h, Fintype.sum_ite_eq']

private lemma pair_fibre (f : σ → σ) (m : σ →₀ ℕ) (s v : σ) (hne : s ≠ v)
    (h : ∀ t, s = f t ↔ t = s ∨ t = v) : m.mapDomain f s = m s + m v := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.single_apply, h]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun t => t = s ∨ t = v) = {s,v}
    from by ext; simp, Finset.sum_pair hne]

end Fibres

theorem colour_y (m : Exp n r) (k : Fin n) :
    m.mapDomain (colour i j) (yVar k) = m (yVar k) := by
  apply unique_fibre
  rintro (⟨a,l⟩|l|l) <;> simp [colour,xVar,yVar,gVar,eq_comm]

theorem colour_x (m : Exp n r) {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    m.mapDomain (colour i j) (xVar k) = m (xVar k) := by
  apply unique_fibre
  rintro (⟨a,l⟩|l|l) <;> by_cases e : l = j <;>
    simp [colour,xVar,yVar,gVar,e] <;> grind

theorem colour_g (m : Exp n r) (a : Fin r) {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    m.mapDomain (colour i j) (gVar a k) = m (gVar a k) := by
  apply unique_fibre
  rintro (⟨b,l⟩|l|l) <;> by_cases e : l = j <;>
    simp [colour,xVar,yVar,gVar,e] <;> grind

theorem colour_x_pair (h : i ≠ j) (m : Exp n r) :
    m.mapDomain (colour i j) (xVar i) = m (xVar i) + m (xVar j) := by
  apply pair_fibre _ _ _ _ (by simpa [xVar] using h)
  rintro (⟨a,l⟩|l|l) <;> by_cases e : l = j <;>
    simp [colour,xVar,yVar,gVar,e]
  grind

theorem colour_g_pair (h : i ≠ j) (m : Exp n r) (a : Fin r) :
    m.mapDomain (colour i j) (gVar a i) = m (gVar a i) + m (gVar a j) := by
  apply pair_fibre _ _ _ _ (by simpa [gVar] using h)
  rintro (⟨b,l⟩|l|l) <;> by_cases e : l = j <;>
    simp [colour,xVar,yVar,gVar,e] <;> grind

theorem w_eq (m : Exp n r) :
    Finsupp.weight (weight i j c) m =
      ((∑ a : Fin r with a < c, m (gVar a i)) + ∑ a : Fin r with c < a, m (gVar a j)) +
        (m (xVar j) + m (yVar j)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [weight, smul_eq_mul, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
    Fintype.sum_ite_eq', gVar, xVar, yVar, Finset.sum_filter]

theorem head_weight (h : i ≠ j) (m : Exp n r) :
    Finsupp.weight (weight i j c) (m.mapDomain (cut i j c h).head) =
      ((∑ a : Fin r with a < c, m (gVar a i)) + ∑ a : Fin r with c < a, m (gVar a j)) +
        (m (xVar j) + m (yVar j)) := by
  rw [w_eq]
  let D := cut i j c h
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro a ha
    exact D.marked_head m _ (by simp [D,cut,marked,gVar,(Finset.mem_filter.mp ha).2])
  · apply Finset.sum_congr rfl
    intro a ha
    exact D.marked_head m _ (by simp [D,cut,marked,gVar,(Finset.mem_filter.mp ha).2])
  · exact D.marked_head m _ (by simp [D,cut,marked,xVar])
  · rw [← colour_y i j, ← colour_y i j m]
    exact DFunLike.congr_fun (D.colour_head m) (yVar j)

theorem col_degree (m : Exp n r) :
    Finsupp.weight (columnWeight n r) m i = ∑ a, m (gVar a i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Pi.add_apply]
  simp [columnWeight, gVar, Pi.single_apply, Finset.sum_apply]

end IsoComm.Chart.Pivot
