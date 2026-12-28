import Proof.Based
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial substitution on rows of decorated determinants

The coefficient ring consists of the two ordered lists of eigenvalues.
Substituting polynomial combinations of rows preserves every determinant
degree. In particular one may replace a new row by the Koszul relation
between two of the old rows.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Matrix

variable {n r s t d : ℕ}

abbrev Coeff (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ

/-- Include the coefficient variables among all the variables. -/
def includeCoeff (r : ℕ) : Coeff n →ₐ[ℂ] PolyR n r := rename Sum.inr

scoped instance rowAlgebra : Algebra (Coeff n) (PolyR n r) :=
  (includeCoeff r).toRingHom.toAlgebra

theorem smul_eq (a : Coeff n) (P : PolyR n r) : a • P = includeCoeff r a * P := rfl

lemma coeff_generated (a : Coeff n) : Generated 0 (includeCoeff r a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [includeCoeff, rename_C]; exact .const _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ i hp =>
    rw [map_mul, includeCoeff, rename_X]
    cases i with
    | inl j => exact hp.x j
    | inr j => exact hp.y j

/-- The three groups of variables. -/
def v (i : Fin r) (j : Fin n) : PolyR n r := X (.inl (i,j))
def x (j : Fin n) : PolyR n r := X (.inr (.inl j))
def y (j : Fin n) : PolyR n r := X (.inr (.inr j))

abbrev Rows (n r s : ℕ) := Fin r → Fin n → PolyR n s

def subst (f : Rows n r s) : PolyR n r →ₐ[ℂ] PolyR n s :=
  aeval (Sum.elim (Function.uncurry f) (fun z => X (.inr z)))

@[simp] theorem subst_v (f : Rows n r s) (i : Fin r) (j : Fin n) :
    subst f (v i j) = f i j := aeval_X _ _

@[simp] theorem subst_eig (f : Rows n r s) (z : Fin n ⊕ Fin n) :
    subst f (X (.inr z)) = X (.inr z) := aeval_X _ _

@[simp] theorem subst_x (f : Rows n r s) (j : Fin n) :
    subst f (x j) = x j := subst_eig _ _

@[simp] theorem subst_y (f : Rows n r s) (j : Fin n) :
    subst f (y j) = y j := subst_eig _ _

theorem subst_coeff (f : Rows n r s) (a : Coeff n) :
    subst f (includeCoeff r a) = includeCoeff s a := by
  have he : (subst f).comp (includeCoeff r) = includeCoeff s := by
    apply MvPolynomial.algHom_ext
    intro z
    rw [AlgHom.comp_apply, includeCoeff, includeCoeff, rename_X, rename_X, subst_eig]
  exact DFunLike.congr_fun he a

theorem subst_smul (f : Rows n r s) (a : Coeff n) (P : PolyR n r) :
    subst f (a • P) = a • subst f P := by
  rw [smul_eq, smul_eq, map_mul, subst_coeff]

def linear (f : Rows n r s) : PolyR n r →ₗ[Coeff n] PolyR n s where
  toFun := subst f
  map_add' := map_add _
  map_smul' := subst_smul f

theorem subst_comp (f : Rows n r s) (g : Rows n s t) :
    (subst g).comp (subst f) = subst (fun i j => subst g (f i j)) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|z)
  · change subst g (subst f (v i j)) = subst _ (v i j)
    rw [subst_v, subst_v]
  · rw [AlgHom.comp_apply, subst_eig, subst_eig, subst_eig]

theorem subst_swap {s' : ℕ} (f : Rows n r s) (g : Rows n s t) (f' : Rows n r s') (g' : Rows n s' t)
    (h : ∀ i j, subst g (f i j) = subst g' (f' i j)) (P : PolyR n r) :
    subst g (subst f P) = subst g' (subst f' P) := by
  have he : (subst g).comp (subst f) = (subst g').comp (subst f') := by
    rw [subst_comp, subst_comp, show (fun i j => subst g (f i j)) =
      (fun i j => subst g' (f' i j)) from _root_.funext fun i => _root_.funext (h i)]
  exact DFunLike.congr_fun he P

/-- Each row is a sum of decorated target rows with coefficient-polynomial factors. -/
structure Expansion (f : Rows n r s) (ι : Type*) [Fintype ι] where
  index : Fin r → ι → Fin s
  a : Fin r → ι → ℕ
  b : Fin r → ι → ℕ
  c : Fin r → ι → PolyR n s
  gen : ∀ i k, Generated 0 (c i k)
  eq : ∀ i j, f i j = ∑ k, c i k * (v (index i k) j * x j ^ a i k * y j ^ b i k)

variable {f : Rows n r s} {ι : Type*} [Fintype ι]

lemma Expansion.det (E : Expansion f ι) (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    Generated 1 (subst f (detTerm rows a b)) := by
  have h := Generated.det_sum (ι := fun _ => ι) (fun i k => E.index (rows i) k)
    (fun i k => E.a (rows i) k + a i) (fun i k => E.b (rows i) k + b i)
    (fun i k => E.c (rows i) k) (fun i k => E.gen _ _)
  have hm : (subst f).mapMatrix (Matrix.of fun i j =>
      v (rows i) j * x j ^ a i * y j ^ b i) = Matrix.of fun i j => ∑ k, E.c (rows i) k *
      (v (E.index (rows i) k) j * x j ^ (E.a (rows i) k + a i) * y j ^ (E.b (rows i) k + b i)) := by
    apply Matrix.ext
    intro i j
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply]
    rw [map_mul, map_mul, map_pow, map_pow, subst_v, subst_x, subst_y, E.eq,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_add]
    ring
  change Generated 1 (subst f (Matrix.of fun i j => v (rows i) j * x j ^ a i * y j ^ b i).det)
  rw [AlgHom.map_det, hm]
  exact h

theorem Expansion.generated (E : Expansion f ι) {P : PolyR n r} (hP : Generated d P) :
    Generated d (subst f P) := by
  induction hP with
  | zero => rw [map_zero]; exact .zero _
  | const => rw [subst, aeval_C, algebraMap_eq]; exact .const _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | x i _ hp => rw [map_mul, subst_eig]; exact hp.x i
  | y i _ hp => rw [map_mul, subst_eig]; exact hp.y i
  | det rows a b _ hp => rw [map_mul]; exact hp.mul (E.det rows a b)


/-- Replace the last colour by the relation x·a − y·b. -/
def relation (a b : Fin r) : Rows n (r+1) r :=
  Fin.lastCases (motive := fun _ => Fin n → PolyR n r)
    (fun j => v a j * x j - v b j * y j) v

@[simp] theorem relation_last (a b : Fin r) (j : Fin n) :
    relation a b (Fin.last r) j = v a j * x j - v b j * y j := by
  rw [relation, Fin.lastCases_last]

@[simp] theorem relation_cast (a b i : Fin r) (j : Fin n) :
    relation a b i.castSucc j = v i j := by
  rw [relation, Fin.lastCases_castSucc]

def relationExpansion (a b : Fin r) : Expansion (relation (n := n) a b) Bool where
  index := Fin.lastCases (motive := fun _ => Bool → Fin r)
    (fun k => if k then a else b) (fun i _ => i)
  a := Fin.lastCases (motive := fun _ => Bool → ℕ)
    (fun k => if k then 1 else 0) (fun _ _ => 0)
  b := Fin.lastCases (motive := fun _ => Bool → ℕ)
    (fun k => if k then 0 else 1) (fun _ _ => 0)
  c := Fin.lastCases (motive := fun _ => Bool → PolyR n r)
    (fun k => if k then 1 else -1) (fun _ k => if k then 1 else 0)
  gen := by
    intro i k
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      cases k
      · exact Generated.one.neg
      · exact .one
    | cast i =>
      rw [Fin.lastCases_castSucc]
      cases k
      · exact .zero _
      · exact .one
  eq := by
    intro i j
    cases i using Fin.lastCases <;> simp [sub_eq_add_neg]

lemma relation_generated (a b : Fin r) {P : PolyR n (r+1)} (hP : Generated d P) :
    Generated d (subst (relation a b) P) :=
  (relationExpansion a b).generated hP

/-- Double a single colour. This detects row degree one over ℂ. -/
def double (a : Fin r) : Rows n r r :=
  fun i j => if i = a then 2 * v i j else v i j

/-- Exchange two colours. -/
def exchange (a b : Fin r) : Rows n r r :=
  fun i j => v (Equiv.swap a b i) j

theorem rel_double (a b i : Fin r) (hai : a ≠ i) (hbi : b ≠ i) (P : PolyR n (r+1)) :
    subst (double i) (subst (relation a b) P) =
      subst (relation a b) (subst (double i.castSucc) P) := by
  apply subst_swap
  intro s j
  cases s using Fin.lastCases with
  | last => simp [double, hai, hbi, Ne.symm (Fin.castSucc_ne_last i)]
  | cast s =>
    by_cases hs : s = i <;> simp [double, hs, map_ofNat]

theorem rel_exchange (a b i k : Fin r) (hai : a ≠ i) (hbi : b ≠ i)
    (hak : a ≠ k) (hbk : b ≠ k) (P : PolyR n (r+1)) :
    subst (exchange i k) (subst (relation a b) P) =
      subst (relation a b) (subst (exchange i.castSucc k.castSucc) P) := by
  apply subst_swap
  intro s j
  cases s using Fin.lastCases with
  | last =>
    simp [exchange, Equiv.swap_apply_def, hai, hbi, hak, hbk,
      Ne.symm (Fin.castSucc_ne_last i), Ne.symm (Fin.castSucc_ne_last k)]
  | cast s =>
    by_cases hs : s = i <;> by_cases ht : s = k <;>
      simp [exchange, Equiv.swap_apply_def, hs, ht]

/-- Consecutive substitutions identify the last two rows. -/
theorem rel_rel_exchange (a b : Fin r) (P : PolyR n (r+2)) :
    subst (relation a b) (subst (relation a.castSucc b.castSucc)
      (subst (exchange (Fin.last r).castSucc (Fin.last (r+1))) P)) =
    subst (relation a b) (subst (relation a.castSucc b.castSucc) P) := by
  let F := (subst (n := n) (relation a b)).comp (subst (relation a.castSucc b.castSucc))
  have he : F.comp (subst (exchange (Fin.last r).castSucc (Fin.last (r+1)))) = F := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change F (subst (exchange (Fin.last r).castSucc (Fin.last (r+1))) (v i j)) = F (v i j)
      rw [subst_v]
      by_cases h : i = (Fin.last r).castSucc
      · subst i; simp [F, exchange]
      by_cases hk : i = Fin.last (r+1)
      · subst i; simp [F, exchange]
      rw [exchange, Equiv.swap_apply_of_ne_of_ne h hk]
    · rw [AlgHom.comp_apply, subst_eig]
  exact DFunLike.congr_fun he P

end IsoComm.Chart.Row
