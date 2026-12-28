import Proof.V23Last
import Proof.V23Stable

/-! # The single-input formulas in Remark 2.6 and Definition 4.9 -/

noncomputable section
namespace IsoComm.V23.Last
open V19 V19.Cx V19.Polygraph V19.Evaluation Cov Coloring Tensors MvPolynomial
open scoped TensorProduct Classical
attribute [local instance] V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ}

lemma single_product (n : ℕ) (j : Fin m) (h : Plane) :
    slots n (Function.update (fun _ => 1) j h) = slot j h := by
  rw [slots, Finset.prod_eq_single j, Function.update_self]
  · intro k _ hk
    rw [Function.update_of_ne hk,map_one]
  · simp

theorem single_input (x : last n m) (j : Fin m) (h : Plane) (w : Fin m → Fin n → Norm n) :
    evaluate (actQ Finset.univ (slot j h) x) w =
      evaluate x (Function.update w j ((xy n h).mulVec (w j))) := by
  rw [← single_product n j h,multiply_tensor]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hi,Function.update_of_ne hi,map_one,Matrix.one_mulVec]

lemma rename_slot (σ : Orderings m) (j : Fin m) (h : Plane) :
    qPoly σ (slot (n := n) j h) = slot (σ j) h := by
  rw [qPoly,Cx.ev,slot,rename_rename,slot]
  congr 2
  funext b
  cases b <;> rfl

lemma conjugation (σ : Orderings m) (j : Fin m) (h : Plane) (d : ℕ) (v : term n m d) :
    termS n d σ (termQ d (slot j h) (termS n d σ⁻¹ v)) = termQ d (slot (σ j) h) v := by
  funext D
  simp only [termS_apply,termQ_apply,actS_actQ,rename_slot]
  rw [← actS_mul σ σ⁻¹ (v D),mul_inv_cancel,actS_one (v D)]

theorem conjugation_stalk (P : Ideal (TestPoly n m)) [P.IsPrime]
    (σ : Orderings m) (j : Fin m) (h : Plane) (d : ℕ) (v : stalkTerm P d) :
    stalkS P d σ (stalkQ P d (slot j h) (stalkS P d σ⁻¹ v)) =
      stalkQ P d (slot (σ j) h) v := by
  have he : (termS n d σ).comp ((termQ d (slot j h)).comp (termS n d σ⁻¹)) =
      termQ d (slot (σ j) h) := LinearMap.ext (conjugation σ j h d)
  change (LocalizedModule.map P.primeCompl (termS n d σ)).comp
    ((LocalizedModule.map P.primeCompl (termQ d (slot j h))).comp
    (LocalizedModule.map P.primeCompl (termS n d σ⁻¹))) v = _
  rw [Depth.localize_comp,Depth.localize_comp,he]

def full (m : ℕ) : Cell m m := ⟨Finset.univ,by simp⟩

lemma unique_cell (D : Cell m m) : D = full m :=
  Subtype.ext (Finset.eq_univ_of_card D.val (by rw [Fintype.card_fin]; exact D.property))

def topIso (n m : ℕ) : term n m m ≃ₗ[TestPoly n m] last n m where
  toFun f := f (full m)
  invFun z D := (unique_cell D).symm ▸ (show (covCube n m).obj (full m).val from z)
  left_inv f := by
    funext D
    rw [unique_cell D]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def globalTop (n m : ℕ) : term n m m ≃ₗ[TestPoly n m] TensorHom n m :=
  (topIso n m).trans (asHom n m)

theorem globalTop_perm (v : term n m m) (σ : Orderings m) (w : Fin m → Standard n) :
    (globalTop n m (termS n m σ v)).val (⨂ₜ[ℂ] i, w i) =
      (globalTop n m v).val (⨂ₜ[ℂ] i, w (σ i)) :=
  permute_tensor (topIso n m v) σ w

end IsoComm.V23.Last
