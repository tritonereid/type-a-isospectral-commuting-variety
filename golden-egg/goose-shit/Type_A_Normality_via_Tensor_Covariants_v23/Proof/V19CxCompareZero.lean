import Proof.V19CxCovZero
import Proof.V19CxSwap

/-!
# The global degree-zero comparison of Proposition 5.1
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring MvPolynomial

lemma graph_ev (i : Fin n) (k : Fin m) (p : R n m) :
    graph i k (ev (label k i) p) = graph i k p := by
  suffices (graph i k).comp (ev (label k i)) = graph i k from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ((j|j)|(l|l))
  · simp [repl]
  · simp [repl]
  · by_cases h : l = k <;> simp [graph,repl,label,h,varX]
  · by_cases h : l = k <;> simp [graph,repl,label,h,varY]

lemma ev_graph (i : Fin n) (k : Fin m) (p : R n m) :
    ev (label k i) (graph i k p) = ev (label k i) p := by
  suffices (ev (label k i)).comp (graph i k) = ev (label k i) from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ((j|j)|(l|l))
  · by_cases h : j = i <;> simp [graph,repl,label,h,varX]
  · by_cases h : j = i <;> simp [graph,repl,label,h,varY]
  · simp [graph]
  · simp [graph]

lemma union_support (n m : ℕ) :
    unionIdeal n m = supportIdeal m (Finset.univ : Finset (Fin n)) := by
  ext p
  rw [mem_union,mem_supportIdeal]
  constructor
  · intro h i _ k
    rw [← graph_ev i k p,h k i,map_zero]
  · intro h k i
    rw [← ev_graph i k p,h i (Finset.mem_univ _) k,map_zero]

def asSupport (n m : ℕ) :
    (Orderings m → unionIdeal n m) ≃ₗ[R n m]
      (Orderings m → supportIdeal m (Finset.univ : Finset (Fin n))) where
  toFun p σ := ⟨(p σ).val,by rw [← union_support]; exact (p σ).property⟩
  invFun p σ := ⟨(p σ).val,by rw [union_support]; exact (p σ).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def comparison51H0 (n m : ℕ) :
    LinearMap.ker ((covCube n m).d 0) ≃ₗ[R n m]
      LinearMap.ker ((twist m (Finset.univ : Finset (Fin n))).cube.d 1) :=
  ((covH0 n m).symm.trans (asSupport n m)).trans (twistH0 m _)

theorem comparison51H0_apply (p : Orderings m → unionIdeal n m)
    (E : Cell (count n m) 1) (σ : Orderings m) :
    ((comparison51H0 n m (covH0 n m p)).val E :
      (twist m (Finset.univ : Finset (Fin n))).part E.val).val σ = embed n m (p σ).val :=
  congrArg (fun q : Orderings m → unionIdeal n m => embed n m (q σ).val)
    ((covH0 n m).symm_apply_apply p)

end IsoComm.V19.Hilb.Incidence
