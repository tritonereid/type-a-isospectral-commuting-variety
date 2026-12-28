import Proof.StairSorted
import Proof.StairEliminate
import Proof.StairBasis
import Proof.Antisym

/-!
# Layered determinants decorated by polynomials in labels and steps

A left variable names a fixed column. A right variable names the column
chosen for the indicated step of a term in the determinant expansion.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Equiv

variable {n m d : ℕ}

abbrev Both (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℂ

def pack (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ) (H : Both n m) : PolyR n m :=
  ∑ σ : Assign n d, rename yVar
    (C (sign σ) * rename (Sum.elim id (color e σ)) H) * mon (color e σ) (height e k σ)

variable (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)

lemma pack_mul (H : Both n m) (p : Y n) :
    pack e k (H * rename Sum.inl p) = pack e k H * rename yVar p := by
  rw [pack,pack,Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul (rename (Sum.elim id (color e σ))),rename_rename]
  change rename yVar (_ * (_ * rename (id : Fin n → Fin n) p)) * _ = _
  rw [rename_id,AlgHom.id_apply,← mul_assoc,map_mul,mul_right_comm]

lemma pack_sum {ι : Type*} (S : Finset ι) (H : ι → Both n m) :
    pack e k (∑ i ∈ S, H i) = ∑ i ∈ S, pack e k (H i) := by
  simp only [pack,map_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

def withY (t : Fin m) : Row.Rows n m m := fun u j =>
  (if u = t then Row.y j else 1) * Row.v u j

lemma withY_decorated (t u : Fin m) : Row.Decorated (n := n) (withY t u) := by
  unfold withY
  by_cases hu : u = t
  · simp only [hu,ite_true]
    exact (Row.Decorated.row t).ymul
  · simp only [hu,ite_false,one_mul]
    exact Row.Decorated.row u

lemma withY_fixed (t : Fin m) (p : Y n) :
    Row.subst (withY t) (rename yVar p) = (rename yVar p : PolyR n m) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Row.subst]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,rename_X,map_mul,hp]
    exact congrArg (_ * ·) (Row.subst_y _ i)

lemma withY_mon (t : Fin m) (g : Fin m → Fin n) (x : Fin n → ℕ) :
    Row.subst (withY t) (mon g x) = X (yVar (g t)) * mon g x := by
  change Row.subst _ ((∏ u, Row.v u (g u)) * ∏ j, Row.x j ^ x j) =
    Row.y _ * ((∏ u, Row.v u (g u)) * ∏ j, Row.x j ^ x j)
  simp only [map_mul,map_prod,map_pow,Row.subst_v,Row.subst_x,withY,
    Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,mul_assoc]

lemma pack_right (H : Both n m) (t : Fin m) :
    pack e k (H * X (.inr t)) = Row.subst (withY t) (pack e k H) := by
  rw [pack,pack,map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul (Row.subst _),withY_fixed,withY_mon,
    map_mul (rename (Sum.elim id (color e σ))),rename_X,
    ← mul_assoc,map_mul,rename_X,mul_assoc]
  rfl

theorem pack_generated (H : Both n m) : Generated d (pack e k H) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    have he : pack e k 1 = ∑ σ : Assign n d,
        rename yVar (C (sign σ) * factor (fun _ => ∅) (color e σ)) *
          mon (color e σ) (height e k σ + 0) := by simp [pack,factor]
    have hg : Generated d (pack e k 1) := he.symm ▸ expansion e k (fun _ => ∅) 0
    simpa only [one_mul,rename_C] using
      (show Generated d (pack e k (1 * rename Sum.inl (C c : Y n))) by
        rw [pack_mul]
        exact hg.mul (y_zero _))
  | add p q hp hq =>
    simpa only [pack,map_add,mul_add,add_mul,Finset.sum_add_distrib] using hp.add hq
  | mul_X H t ih =>
    cases t with
    | inl i =>
      rw [← rename_X (R := ℂ) Sum.inl i,pack_mul,rename_X]
      exact ih.y _
    | inr t =>
      rw [pack_right]
      exact Row.decorated_generated _ (withY_decorated t) ih

end IsoComm.Chart.Stair
