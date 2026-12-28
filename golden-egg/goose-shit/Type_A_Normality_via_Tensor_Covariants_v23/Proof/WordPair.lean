import Proof.WordCollapse
import Proof.ColumnWeight

/-!
# Polynomial form of the degree-one equations

For a multilinear polynomial the first-order condition along a pair arc
amounts to vanishing when the slots are identified. Column homogeneity
accounts for the arbitrary proportionality constant.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ} {i j : Fin n}

def point (g : Matrix (Fin r) (Fin n) ℂ) (a b : Fin n → ℂ) : VarsR n r → ℂ
  | .inl (s,k) => g s k
  | .inr (.inl k) => a k
  | .inr (.inr k) => b k

theorem eval_pair_zero (i j : Fin n) (g : Matrix (Fin r) (Fin n) ℂ) (a b : Fin n → ℂ)
    (c u v : ℂ) (P : PolyR n r) :
    (pairPolynomial i j g a b c u v P).eval 0 =
      eval (point g a b) (rename (collapse i j) (aeval (colRescale j c) P)) := by
  unfold pairPolynomial
  induction P using MvPolynomial.induction_on with
  | C z => rw [aeval_C,aeval_C,Polynomial.algebraMap_eq,Polynomial.eval_C,
      algebraMap_eq,rename_C,eval_C]
  | add P Q h k => rw [map_add,Polynomial.eval_add,map_add,map_add,map_add,h,k]
  | mul_X P s h =>
    rw [map_mul,Polynomial.eval_mul,map_mul,map_mul,map_mul,h,aeval_X,aeval_X]
    refine congrArg (HMul.hMul _) ?_
    rcases s with ⟨r,k⟩|(k|k) <;> by_cases e : k = j <;>
      simp [colRescale,columnWeight,pairVar,collapse,CRT.merge,
        point,gVar,xVar,yVar,e]

theorem pair_iff_collapse {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1)) :
    PairDivisible 1 P ↔ ∀ i j, i ≠ j → rename (collapse i j) P = 0 := by
  constructor
  · intro h i j hij
    apply MvPolynomial.funext
    intro f
    let g := Matrix.of fun a k => f (gVar a k)
    let x (k) := f (xVar k)
    let y (k) := f (yVar k)
    have he : point g x y = f := by
      funext s
      rcases s with ⟨a,k⟩|(k|k) <;> rfl
    have hf := h i j hij g x y 1 0 0
    rw [pow_one, Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,eval_pair_zero,
      colRescale_of_weight hw, he] at hf
    simpa using hf
  · intro h i j hij g x y c u v
    rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,eval_pair_zero,
      colRescale_of_weight hw,map_mul,h i j hij,mul_zero,map_zero]

theorem poly_pair_iff (F : Family n r D) : PairDivisible 1 (poly F) ↔ F ∈ space n r D := by
  rw [pair_iff_collapse (poly_weight F),mem_space_iff]
  exact ⟨fun h m i j hij => (collapse_zero_iff F hij).mp (h i j hij) m,
    fun h i j hij => (collapse_zero_iff F hij).mpr (fun m => h m i j hij)⟩

end IsoComm.Chart.Word
