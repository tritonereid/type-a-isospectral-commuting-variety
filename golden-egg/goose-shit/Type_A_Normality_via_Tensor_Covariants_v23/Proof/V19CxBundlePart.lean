import Proof.V19CxBundleGeneric
import Proof.V19CxLinearTwist

/-!
# Pullback of a bundle with all exterior ideal factors
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


variable (E : Bundle n m) (J : Finset (Fin n))

abbrev BundlePart (S : Finset (Fin (count n m))) :=
  U S ⊗[base n m S] (E.obj S ⊗[base n m S] BaseTensor S J)

def bundleEquiv (hS : S.Nonempty) : BundlePart E J S ≃ₗ[base n m S] E.part J S :=
  tensorCongr ((pullTensor hS J).restrictScalars (base n m S)) (E.obj S)

lemma bundle_tmul (hS : S.Nonempty) (x : U S) (v : E.obj S) (y : BaseTensor S J) :
    bundleEquiv E J hS (x ⊗ₜ[base n m S] (v ⊗ₜ[base n m S] y)) =
      pullTensor hS J (x ⊗ₜ[base n m S] y) ⊗ₜ[base n m S] v :=
  tensorCongr_tmul ((pullTensor hS J).restrictScalars (base n m S)) x v y

def bundleLinear (hS : S.Nonempty) : BundlePart E J S ≃ₗ[R n m] E.part J S where
  toEquiv := (bundleEquiv E J hS).toEquiv
  map_add' := map_add (bundleEquiv E J hS)
  map_smul' r w := by
    change bundleEquiv E J hS (r • w) = r • bundleEquiv E J hS w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [tmul_add,smul_add,map_add,ha,hb,map_add,smul_add]
      | tmul v y =>
        rw [smul_tmul',bundle_tmul,bundle_tmul,smul_tmul']
        exact congrArg (fun z => z ⊗ₜ[base n m S] v)
          (map_smul ((pullTensor hS J).restrictScalars (R n m)) r (x ⊗ₜ[base n m S] y))

def bundleRes (h : S ⊆ T) : BundlePart E J S →ₛₗ[inclBase h] BundlePart E J T :=
  TensorProduct.map (orderedRes h) (TensorProduct.map (E.res h) (baseTensorRes h J))

lemma bundleRes_tmul (h : S ⊆ T) (x : U S) (v : E.obj S) (y : BaseTensor S J) :
    bundleRes E J h (x ⊗ₜ[base n m S] (v ⊗ₜ[base n m S] y)) =
      orderedRes h x ⊗ₜ[base n m T] (E.res h v ⊗ₜ[base n m T] baseTensorRes h J y) := by
  rw [bundleRes,map_tmul,map_tmul]

theorem bundle_natural (hS : S.Nonempty) (h : S ⊆ T) (w : BundlePart E J S) :
    bundleEquiv E J (hS.mono h) (bundleRes E J h w) =
      E.step J h (bundleEquiv E J hS w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [tmul_add,map_add,map_add,ha,hb,map_add,map_add]
    | tmul v y =>
      rw [bundleRes_tmul,bundle_tmul,bundle_tmul,Bundle.step_tmul,← pullTensor_natural hS h]
      rw [plainRes,map_tmul]

end IsoComm.V19.Hilb.External

