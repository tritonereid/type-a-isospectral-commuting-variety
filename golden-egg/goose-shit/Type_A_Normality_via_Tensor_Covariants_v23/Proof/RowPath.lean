import Proof.RowSlope

/-!
# A partial contraction of the Koszul relation

A single affine path of row substitutions deforms the scalar dilation to
a change that collapses the relation in any chosen collection of columns.
The old alternating slots must undergo exactly the same change as the
relation. A new slot is reserved for the direction of polarization.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Equiv

variable {n r q d : ℕ} {u : Fin q → Fin r} {a b : Fin r} {P : PolyR n r}

structure Frame (r q : ℕ) where
  a : Fin r
  b : Fin r
  u : Fin q → Fin r
  ne : a ≠ b
  inj : Function.Injective u
  left : ∀ i, u i ≠ a
  right : ∀ i, u i ≠ b

def frame (hab : a ≠ b) (q : ℕ) : Frame (r+q) q where
  a := a.castAdd q
  b := b.castAdd q
  u := Fin.natAdd r
  ne := (Fin.castAdd_injective r q).ne hab
  inj := Fin.natAdd_injective q r
  left i := (base_ne_aux a i).symm
  right i := (base_ne_aux b i).symm

/-- The Koszul relation considered as an ordinary polynomial row. -/
def rel (a b : Fin r) (j : Fin n) : PolyR n r := v a j * x j - v b j * y j

lemma rel_decorated (a b : Fin r) : Decorated (n := n) (rel a b) := by
  simpa only [rel, mul_comm] using!
    (Decorated.row (n := n) a).xmul.sub (Decorated.row b).ymul

/-- Parameters of the contraction. Typically U is a polynomial inverse of
x + c y with denominator D, only on a selected subset of the columns. -/
structure Contraction (n : ℕ) where
  c : Coeff n
  D : Coeff n
  U : Fin n → Coeff n
  good : Multiplier U

namespace Contraction

variable (H : Contraction n) (s : ℂ) (f : Frame r q)

/-- Columnwise multiplier of the relation. -/
def L (j : Fin n) := line H.c j * H.U j
def M (j : Fin n) := H.D - C s * H.L j

lemma mult_L : Multiplier H.L := (mult_line _).mul H.good
lemma mult_M : Multiplier (H.M s) := (Multiplier.const _).sub ((Multiplier.const _).mul H.mult_L)

def rows (a b : Fin r) (W : Fin r → Fin n → Coeff n) : Rows n r r :=
  fun i j => if i = a then
      includeCoeff r H.D * v a j - includeCoeff r (C s * H.U j) * rel a b j
    else if i = b then
      includeCoeff r H.D * v b j + includeCoeff r (C s * H.c * H.U j) * rel a b j
    else includeCoeff r (W i j) * v i j

lemma decorated (a b : Fin r) (W : Fin r → Fin n → Coeff n)
    (hw : ∀ i, Multiplier (W i)) (i : Fin r) : Decorated (H.rows s a b W i) := by
  unfold rows
  by_cases hi : i = a
  · subst i
    simpa only [↓reduceIte] using!
      ((Decorated.row a).coeff H.D).sub
        (((Multiplier.const (C s)).mul H.good) (rel_decorated a b))
  by_cases hj : i = b
  · subst i
    simpa only [hi, ↓reduceIte] using!
      ((Decorated.row b).coeff H.D).add
        (((Multiplier.const (C s * H.c)).mul H.good) (rel_decorated a b))
  simpa only [hi, hj, ↓reduceIte] using! hw i (Decorated.row i)

lemma double_comm (W : Fin r → Fin n → Coeff n) {i : Fin r}
    (hi : i ≠ a) (hj : i ≠ b) (P : PolyR n r) :
    subst (double i) (subst (H.rows s a b W) P) =
      subst (H.rows s a b W) (subst (double i) P) := by
  apply subst_swap
  intro k j
  by_cases h : k = i
  · subst k
    simp [double, rows, hi, hj, subst_coeff, map_ofNat]
    ring
  by_cases ha : k = a
  · subst k; simp [double, rows, rel, hi.symm, hj.symm, subst_coeff]
  by_cases hb : k = b
  · subst k; simp [double, rows, rel, ha, hi.symm, hj.symm, subst_coeff]
  simp [double, rows, h, ha, hb, subst_coeff]

lemma exchange_comm (W : Fin r → Fin n → Coeff n) {i k : Fin r}
    (hai : i ≠ a) (hbi : i ≠ b) (hak : k ≠ a) (hbk : k ≠ b)
    (he : W i = W k) (P : PolyR n r) :
    subst (exchange i k) (subst (H.rows s a b W) P) =
      subst (H.rows s a b W) (subst (exchange i k) P) := by
  apply subst_swap
  intro l j
  have ha : swap i k a = a := swap_apply_of_ne_of_ne hai.symm hak.symm
  have hb : swap i k b = b := swap_apply_of_ne_of_ne hbi.symm hbk.symm
  have ha' : swap i k l = a ↔ l = a := by rw [swap_apply_eq_iff, ha]
  have hb' : swap i k l = b ↔ l = b := by rw [swap_apply_eq_iff, hb]
  have hs : W (swap i k l) = W l := by
    by_cases h : l = i
    · subst l; rw [swap_apply_left, he]
    by_cases h' : l = k
    · subst l; rw [swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne h h']
  by_cases h : l = a
  · subst l; simp [exchange, rows, rel, ha, hb, subst_coeff]
  by_cases h' : l = b
  · subst l; simp [exchange, rows, rel, ha, hb, h, subst_coeff]
  simp [exchange, rows, ha', hb', h, h', hs, subst_coeff]

def W (k : Fin r) : Fin n → Coeff n :=
  if k ∈ Finset.univ.image f.u then H.M s else fun _ => H.D

@[simp] lemma W_aux (i : Fin q) : H.W s f (f.u i) = H.M s := by
  rw [W, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))]

def liftedW : Fin (r+1) → Fin n → Coeff n :=
  Fin.lastCases (motive := fun _ => Fin n → Coeff n) H.U (H.W s f)

@[simp] lemma liftedW_cast (i : Fin r) : H.liftedW s f i.castSucc = H.W s f i :=
  by rw [liftedW, Fin.lastCases_castSucc]
@[simp] lemma liftedW_last : H.liftedW s f (Fin.last r) = H.U :=
  by rw [liftedW, Fin.lastCases_last]

lemma mult_liftedW (i : Fin (r+1)) : Multiplier (H.liftedW s f i) := by
  cases i using Fin.lastCases with
  | last => rw [liftedW_last]; exact H.good
  | cast i =>
    rw [liftedW_cast,W]
    split
    · exact H.mult_M s
    · exact Multiplier.const _

def T := H.rows s f.a f.b (H.W s f)
def lifted := H.rows s f.a.castSucc f.b.castSucc (H.liftedW s f)

@[simp] lemma T_aux (i : Fin q) (j : Fin n) :
    H.T s f (f.u i) j = includeCoeff r (H.M s j) * v (f.u i) j := by
  simp only [T, rows, ite_eq_right (f.left i), ite_eq_right (f.right i), W_aux]

lemma lifted_form (hp : Form d f.u P) {i : Fin r} (hi : ∀ k, f.u k ≠ i) :
    Form d (Fin.castSucc ∘ f.u) (subst (H.lifted s f) (polar i P)) where
  generated := decorated_generated _ (H.decorated s _ _ _ (H.mult_liftedW s f))
    (polar_generated _ hp.generated)
  linear k := by
    have he := (hp.polar hi).linear k
    rw [Function.comp_apply] at he
    rw [Function.comp_apply, lifted, H.double_comm s _ ((Fin.castSucc_injective _).ne (f.left k))
      ((Fin.castSucc_injective _).ne (f.right k)), he, map_add]
  alt k l hkl := by
    have he := (hp.polar hi).alt k l hkl
    rw [Function.comp_apply, Function.comp_apply] at he
    rw [Function.comp_apply, Function.comp_apply, lifted, H.exchange_comm s _ ((Fin.castSucc_injective _).ne (f.left k))
      ((Fin.castSucc_injective _).ne (f.right k))
      ((Fin.castSucc_injective _).ne (f.left l)) ((Fin.castSucc_injective _).ne (f.right l))
      (by rw [liftedW_cast,liftedW_cast,W_aux,W_aux]), he, map_neg]

lemma lifted_last (i : Fin r) (P : PolyR n r) :
    subst (double (Fin.last r)) (subst (H.lifted s f) (polar i P)) =
      subst (H.lifted s f) (polar i P) + subst (H.lifted s f) (polar i P) := by
  rw [lifted, H.double_comm s _ (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm,
    polar_last, map_add]

lemma T_relation (j : Fin n) :
    subst (H.T s f) (rel f.a f.b j) = includeCoeff r (H.M s j) * rel f.a f.b j := by
  simp only [rel, map_sub, map_mul, subst_v, subst_x, subst_y, T, rows, ↓reduceIte,
    ite_eq_right f.ne.symm, M, L, line, map_add, include_first, include_second]
  ring

end Contraction
end IsoComm.Chart.Row
