import Proof.RankResidual

/-!
# The alternating form obtained by fixing the repeated row

A multilinear obstruction with the row of degree two normalized to the
constant row of ones defines an alternating form in the remaining rows.
The form vanishes whenever one of its inputs is constant.
-/

noncomputable section
namespace IsoComm.Chart.Pinned
open Matrix MvPolynomial FischerRows

variable {n r : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Rows (n r : ℕ) := Fin r → Vec n
abbrev Alt (n r : ℕ) := AlternatingMap ℂ (Vec n) ℂ (Fin r)

def fill (c : Fin (r+1)) (u : Rows n r) : Matrix (Fin (r+1)) (Fin n) ℂ :=
  Matrix.of (c.insertNth (fun _ => 1) u)

@[simp] theorem fill_same (c : Fin (r+1)) (u : Rows n r) :
    fill c u c = (fun _ => 1) := by
  funext j; simp [fill]

@[simp] theorem fill_other (c : Fin (r+1)) (u : Rows n r) (i : Fin r) :
    fill c u (c.succAbove i) = u i := by
  funext j; simp [fill]

theorem fill_update [DecidableEq (Fin r)] (c : Fin (r+1)) (u : Rows n r)
    (i : Fin r) (v : Vec n) :
    fill c (Function.update u i v) = (fill c u).updateRow (c.succAbove i) v := by
  ext a j
  rw [updateRow_apply]
  by_cases ha : a = c
  · subst a; simp [(c.succAbove_ne i).symm]
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
  by_cases hb : b = i
  · subst b; simp
  · simp [hb,Fin.succAbove_right_injective.ne hb]

variable {P : PolyR n (r+1)}

lemma update_monomial {m : VarsR n (r+1) →₀ ℕ} (b : ℂ) (g : Matrix (Fin (r+1)) (Fin n) ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (a : Fin (r+1)) (hm : Finsupp.weight (Row.rowWeight a) m = 1) :
    ∃ (k : Fin n) (t : ℂ), ∀ v : Vec n,
      eval (values (g.updateRow a v) z) (monomial m b) = t * v k := by
  rw [Row.weight_sum] at hm
  obtain ⟨k,hk⟩ := Row.choose_one hm
  let t := b * (∏ i, ∏ j, g (a.succAbove i) j ^ m (.inl (a.succAbove i,j))) *
    (∏ s, z s ^ m (.inr s))
  refine ⟨k,t, fun v => ?_⟩
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fintype.prod_sum_type,Fintype.prod_prod_type,Fin.prod_univ_succAbove _ a]
  have he : (∏ j, v j ^ (if j = k then 1 else (0 : ℕ))) = v k := by
    simp
  simp only [values,Sum.elim_inl,Sum.elim_inr,Function.uncurry,updateRow_apply,
    ite_true,Fin.succAbove_ne,ite_false,hk,he]
  unfold t
  ring

lemma update_add (g : Matrix (Fin (r+1)) (Fin n) ℂ) (z : Fin n ⊕ Fin n → ℂ)
    (a : Fin (r+1)) (h : IsWeightedHomogeneous (Row.rowWeight a) P 1) (u v : Vec n) :
    eval (values (g.updateRow a (u+v)) z) P =
      eval (values (g.updateRow a u) z) P + eval (values (g.updateRow a v) z) P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨k,t,he⟩ := update_monomial (P.coeff m) g z a (h (mem_support_iff.mp hm))
  rw [he,he,he,Pi.add_apply,mul_add]

lemma update_smul (g : Matrix (Fin (r+1)) (Fin n) ℂ) (z : Fin n ⊕ Fin n → ℂ)
    (a : Fin (r+1)) (h : IsWeightedHomogeneous (Row.rowWeight a) P 1) (b : ℂ) (u : Vec n) :
    eval (values (g.updateRow a (b • u)) z) P =
      b * eval (values (g.updateRow a u) z) P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨k,t,he⟩ := update_monomial (P.coeff m) g z a (h (mem_support_iff.mp hm))
  rw [he,he,Pi.smul_apply,smul_eq_mul,mul_left_comm]

structure Shape (P : PolyR n (r+1)) (c : Fin (r+1)) : Prop where
  res : Residual 1 P
  smaller : Interpolation n r 1
  degree : ∀ i, IsWeightedHomogeneous (Row.rowWeight (c.succAbove i)) P 1

variable {c : Fin (r+1)}

def Shape.form (h : Shape P c) (z : Fin n ⊕ Fin n → ℂ) : Alt n r where
  toFun u := eval (values (fill c u) z) P
  map_update_add' u i x y := by
    simp only [fill_update]; exact update_add _ _ _ (h.degree i) _ _
  map_update_smul' u i b v := by
    simp only [fill_update]; exact update_smul _ _ _ (h.degree i) _ _
  map_eq_zero_of_eq' u i j hu hij :=
    h.res.repeated h.smaller (fill c u) z ((Fin.succAbove_right_injective (p := c)).ne hij) (by simpa using hu)

theorem Shape.constant (h : Shape P c) (z : Fin n ⊕ Fin n → ℂ) (u : Rows n r)
    (i : Fin r) (he : u i = 1) : h.form z u = 0 :=
  h.res.repeated h.smaller (fill c u) z (c.succAbove_ne i) (by rw [fill_other,fill_same]; exact he)

end IsoComm.Chart.Pinned
