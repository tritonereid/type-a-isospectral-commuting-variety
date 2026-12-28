import Proof.V19CovEdgeCov
import Proof.V19Fixed

/-!
# The finite family of degree-zero tests for the twisted complex

Averaging the input permutations recovers evaluation at each polynomial
generator. The dual family on every basic open then recovers the original
operator. These pointwise formulas give a linear splitting before passing
to the derived category.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Hilb Cx CategoryTheory
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
variable {n m : ℕ} (J : Finset (Fin n))

abbrev TopOp (m : ℕ) (J : Finset (Fin n)) := (twist m J).cube.Term 1
abbrev TopSec (m : ℕ) (J : Finset (Fin n)) := (plain m J).cube.Term 1

def twist_test (H : R n m) : (twist m J).complex ⟶ (twist m J).complex :=
  Cech.cochainMap (inputQ J H) ≫ ∑ τ : Orderings m, Cech.cochainMap (inputS J τ)

def reading (m : ℕ) (J : Finset (Fin n)) : TopOp m J →ₗ[R n m] TopSec m J :=
  weigh n m • (atOne m J).degree 1

lemma reading_apply (H : R n m) (x : TopOp m J) :
    reading m J (((twist_test J H).f 0).hom x) = (evaluation J H).degree 1 x := by
  have he : ((twist_test J H).f 0).hom x =
      ∑ τ, (inputS J τ).degree 1 ((inputQ J H).degree 1 x) := by
    change ((twist_test J H).f 0).hom x =
      ∑ τ, ((Cech.cochainMap (inputS J τ)).f 0).hom
        (((Cech.cochainMap (inputQ J H)).f 0).hom x)
    change (twist m J).complex.X 0 at x
    rw [twist_test,HomologicalComplex.comp_f,sum_f,ModuleCat.hom_comp,
      LinearMap.comp_apply,ModuleCat.hom_sum,LinearMap.sum_apply]
  rw [he,reading,LinearMap.smul_apply,← map_smul,← trace_proj,right_inverse,eval_input]

abbrev Family (m : ℕ) (J : Finset (Fin n)) := Procesi.Gen n m → TopSec m J

lemma nonempty (D : Cell (count n m) 1) : D.val.Nonempty := by
  rw [← Finset.card_pos,D.property]
  exact Nat.one_pos

def localData (D : Cell (count n m) 1) :
    Family m J →ₗ[R n m] (Procesi.Gen n m → sections D.val J) where
  toFun f t := ⟨(f t D).val, (plain m J).sub _ (f t D).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reassemble (m : ℕ) (J : Finset (Fin n)) : Family m J →ₗ[R n m] TopOp m J :=
  LinearMap.pi fun D => (Submodule.inclusion ((twist m J).part_eq (nonempty D)).symm.le).comp
    ((Procesi.retractTests (nonempty D) J).comp (localData J D))

def collect (x : TopOp m J) : Family m J :=
  fun t => (evaluation J (Procesi.generator n m t)).degree 1 x

lemma reassemble_collect (x : TopOp m J) : reassemble m J (collect J x) = x := by
  funext D
  apply Subtype.ext
  let u : operators D.val J := ⟨(x D).val,(twist m J).sub _ (x D).property⟩
  exact congrArg (fun z : operators D.val J => z.val) (DFunLike.congr_fun (Procesi.retract_tests (nonempty D) J) u)

def contract (t : Procesi.Gen n m) : (twist m J).complex.X 0 ⟶ (twist m J).complex.X 0 :=
  ModuleCat.ofHom ((reassemble m J).comp ((LinearMap.single (R n m) (fun _ => TopSec m J) t).comp (reading m J)))

theorem split_twist (m : ℕ) :
    ∑ t, (twist_test J (Procesi.generator n m t)).f 0 ≫ contract J t = 𝟙 _ := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change TopOp m J at x
  change (∑ t, reassemble m J (LinearMap.single (R n m) (fun _ => TopSec m J) t (reading m J
    (((twist_test J (Procesi.generator n m t)).f 0).hom x)))) = x
  simp only [reading_apply,← map_sum]
  exact (congrArg (reassemble m J) (Finset.univ_sum_single (collect J x))).trans
    (reassemble_collect J x)

end IsoComm.V19.Edge
