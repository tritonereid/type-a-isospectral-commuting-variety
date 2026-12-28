import Proof.V19CxBundlePart

/-!
# Čech differential for the bundle and exterior ideal tensors
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


open Cx CategoryTheory
variable (E : Bundle n m) (J : Finset (Fin n))

def bundleStep (h : S ⊆ T) : BundlePart E J S →ₗ[R n m] BundlePart E J T where
  toFun := bundleRes E J h
  map_add' := map_add (bundleRes E J h)
  map_smul' r w := by
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      simp only [bundleRes,smul_tmul',map_tmul,RingHom.id_apply]
      rfl

abbrev bundleTerm (i : ℕ) :=
  (D : Cell (count n m) (i+1)) → BundlePart E J D.val

def bundleD (i : ℕ) : bundleTerm E J i →ₗ[R n m] bundleTerm E J (i+1) :=
  LinearMap.pi fun D => ∑ k : ↥D.val, sign (R n m) D.val k.val •
    ((bundleStep E J (without_subset D k)).comp (LinearMap.proj (without D k)))

lemma bundleD_apply (i : ℕ) (w : bundleTerm E J i) (D : Cell (count n m) (i+1+1)) :
    bundleD E J i w D = ∑ k : ↥D.val, sign (R n m) D.val k.val •
      bundleStep E J (without_subset D k) (w (without D k)) := by
  simp [bundleD,LinearMap.sum_apply]

lemma pos {t i : ℕ} (D : Cell t (i+1)) : D.val.Nonempty :=
  Finset.card_pos.mp (by rw [D.property]; exact Nat.succ_pos _)

def bundleDegree (i : ℕ) : bundleTerm E J i ≃ₗ[R n m] (E.cube J).Term (i+1) :=
  LinearEquiv.piCongrRight fun D => bundleLinear E J (pos D)

lemma bundleDegree_apply (i : ℕ) (w : bundleTerm E J i) (D : Cell (count n m) (i+1)) :
    bundleDegree E J i w D = bundleLinear E J (pos D) (w D) := rfl

theorem bundle_comm (i : ℕ) (w : bundleTerm E J i) :
    (E.cube J).d (i+1) (bundleDegree E J i w) =
      bundleDegree E J (i+1) (bundleD E J i w) := by
  funext D
  simp only [Cube.d_apply,bundleDegree_apply,bundleD_apply,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (sign (R n m) D.val k.val • ·)
    (bundle_natural E J (pos (without D k)) (without_subset D k) (w (without D k))).symm

theorem bundle_d_d (i : ℕ) (w : bundleTerm E J i) :
    bundleD E J (i+1) (bundleD E J i w) = 0 := by
  apply (bundleDegree E J (i+1+1)).injective
  rw [← bundle_comm,← bundle_comm,Cube.d_d,map_zero]

def bundleComplex : CochainComplex (ModuleCat (R n m)) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of _ (bundleTerm E J i))
    (fun i => ModuleCat.ofHom (bundleD E J i)) (fun i => by
      rw [← ModuleCat.ofHom_comp,show bundleD E J (i+1) ∘ₗ bundleD E J i = 0
        from LinearMap.ext (bundle_d_d E J i)]
      rfl)

def bundleIso : bundleComplex E J ≅ E.transform J :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (bundleDegree E J i).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      dsimp only [bundleComplex,Bundle.transform,CochainComplex.of]
      rw [CochainComplex.of_d,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext (bundle_comm E J i))

end IsoComm.V19.Hilb.External

