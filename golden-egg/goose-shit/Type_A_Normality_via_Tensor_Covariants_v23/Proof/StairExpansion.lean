import Proof.Stair
import Proof.RowSpan

/-!
# Triangular candidates from layered determinants

Give each layer one matrix whose rows are its steps. Each row carries
its own power of the first coordinate and a polynomial in the second
coordinate that kills prescribed alternative columns. Expanding the
product groups terms by their induced colours and final exponents.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open Equiv MvPolynomial

variable {n m d : ℕ}

def entry (t : Fin m) (k : ℕ) (B : Finset (Fin n)) (j : Fin n) : PolyR n m :=
  (∏ i ∈ B, (X (yVar j) - X (yVar i))) * (X (gVar t j) * X (xVar j) ^ k)

def table (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ) (B : Fin m → Finset (Fin n))
    (l : Fin d) : Matrix (Fin n) (Fin n) (PolyR n m) :=
  Matrix.of fun i => entry (e (l,i)) (k (e (l,i))) (B (e (l,i)))

lemma decorated_power (t : Fin m) (k : ℕ) :
    Row.Decorated (n := n) (r := m) (fun j => X (gVar t j) * X (xVar j) ^ k) := by
  induction k with
  | zero => simp only [pow_zero,mul_one]; exact Row.Decorated.row t
  | succ k ih =>
    simpa only [Row.x,xVar,pow_succ,mul_left_comm,mul_assoc,mul_comm] using ih.xmul

lemma decorated_entry (t : Fin m) (k : ℕ) (B : Finset (Fin n)) :
    Row.Decorated (entry t k B) := by
  induction B using Finset.induction_on with
  | empty =>
    unfold entry
    simp only [Finset.prod_empty,one_mul]
    exact decorated_power t k
  | @insert i B hi ih =>
    have he := ih.ymul.sub (ih.coeff (X (.inr i)))
    have hs : entry t k (insert i B) = fun j =>
        Row.y j * entry t k B j - Row.includeCoeff m (X (.inr i)) * entry t k B j := by
      funext j
      rw [← sub_mul,Row.includeCoeff,rename_X]
      simp only [entry,Finset.prod_insert hi,Row.y,yVar,mul_assoc]
    rw [hs]
    exact he

theorem table_generated (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (B : Fin m → Finset (Fin n)) (l : Fin d) :
    Generated 1 (table e k B l).det := by
  let F : Row.Rows n n m := fun i => entry (e (l,i)) (k (e (l,i))) (B (e (l,i)))
  have hh := Row.decorated_det F (fun _ => decorated_entry ..) id (fun _ => 0) (fun _ => 0)
  rw [detTerm,AlgHom.map_det] at hh
  convert hh using 1
  congr 1
  apply Matrix.ext
  intro i j
  simp only [table,Matrix.of_apply,AlgHom.mapMatrix_apply,Matrix.map_apply,
    pow_zero,mul_one,id_eq]
  exact (Row.subst_v F i j).symm

lemma assignment_x (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ) (σ : Assign n d) :
    (∏ t, X (xVar (color e σ t)) ^ k t : PolyR n m) =
      ∏ j, X (xVar j) ^ height e k σ j := by
  rw [← e.prod_comp,Fintype.prod_prod_type]
  simp only [height,← Finset.prod_pow_eq_pow_sum,color_apply]
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Equiv.prod_comp (σ l) (fun j => (X (xVar j) : PolyR n m) ^ k (e (l,(σ l).symm j)))]
  simp

lemma assignment_rows (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (B : Fin m → Finset (Fin n)) (σ : Assign n d) :
    (∏ l, ∏ i, table e k B l i (σ l i)) =
      rename yVar (factor B (color e σ)) * mon (color e σ) (height e k σ) := by
  rw [show (∏ l, ∏ i, table e k B l i (σ l i)) =
      ∏ t, entry t (k t) (B t) (color e σ t) by
    rw [← e.prod_comp,Fintype.prod_prod_type]
    simp only [table,Matrix.of_apply,color_apply]]
  simp only [entry,Finset.prod_mul_distrib,assignment_x,factor,mon,map_prod,map_sub,rename_X]

lemma assignment_terms (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (B : Fin m → Finset (Fin n)) :
    (∏ l, (table e k B l).det) =
      ∑ σ : Assign n d, rename yVar (C (sign σ) * factor B (color e σ)) *
        mon (color e σ) (height e k σ) := by
  simp only [← Matrix.det_transpose (table e k B _),Matrix.det_apply',Matrix.transpose_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib,assignment_rows,map_mul,rename_C,sign,map_prod,mul_assoc]
  simp

theorem expansion (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (B : Fin m → Finset (Fin n)) (base : Fin n → ℕ) :
    Generated d (∑ σ : Assign n d, rename yVar (C (sign σ) * factor B (color e σ)) *
      mon (color e σ) (height e k σ + base)) := by
  have hh : Generated d (∏ l, (table e k B l).det) := by
    simpa using Generated.prod (s := Finset.univ) (k := fun _ => 1)
      (fun l _ => table_generated e k B l)
  have hb : Generated 0 (∏ i, (X (xVar i) : PolyR n m) ^ base i) :=
    Generated.prod_zero fun i _ => (Generated.varX i).pow_zero _
  have ht := hh.mul hb
  rw [Nat.add_zero,assignment_terms,Finset.sum_mul] at ht
  simpa only [mon,Pi.add_apply,pow_add,Finset.prod_mul_distrib,mul_assoc] using ht

end IsoComm.Chart.Stair
