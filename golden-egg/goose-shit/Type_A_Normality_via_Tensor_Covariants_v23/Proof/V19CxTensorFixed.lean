import Proof.V19CxTensorMap
import Proof.V19FixedIso

/-!
# Invariant cochains of the literal twisted tensor product
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ}


open Cx Cech CategoryTheory
variable (m : ℕ) (J : Finset (Fin n))

def tensorFixedTerm (a : ℕ) :
    Submodule (R n m) ((twistModel m J).cube.Term a) where
  carrier := {x | ∀ τ, (tensorS J τ).degree a x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy τ := by rw [map_add,hx τ,hy τ]
  smul_mem' c _ hx τ := by rw [map_smul,hx τ]

theorem mem_tensorFixedTerm (a : ℕ) (x : (twistModel m J).cube.Term a) :
    x ∈ tensorFixedTerm m J a ↔ (twistModel m J).atDegree a x ∈ fixedTerm m J a := by
  constructor
  · intro h τ
    exact ((twistModel m J).map_degree (inputS J τ) a x).symm.trans
      (congrArg _ (h τ))
  · intro h τ
    apply ((twistModel m J).atDegree a).injective
    exact ((twistModel m J).map_degree (inputS J τ) a x).trans (h τ)

def tensorFixedEquiv (a : ℕ) : tensorFixedTerm m J a ≃ₗ[R n m] fixedTerm m J a where
  toFun x := ⟨_,(mem_tensorFixedTerm m J a x.val).mp x.property⟩
  invFun x := ⟨((twistModel m J).atDegree a).symm x.val,
    (mem_tensorFixedTerm m J a _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact x.property)⟩
  map_add' x y := Subtype.ext (map_add ((twistModel m J).atDegree a) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul ((twistModel m J).atDegree a) c x.val)
  left_inv x := Subtype.ext (((twistModel m J).atDegree a).symm_apply_apply x.val)
  right_inv x := Subtype.ext (((twistModel m J).atDegree a).apply_symm_apply x.val)

def tensorFixedD (a : ℕ) :
    tensorFixedTerm m J a →ₗ[R n m] tensorFixedTerm m J (a+1) :=
  (((twistModel m J).cube.d a).comp (tensorFixedTerm m J a).subtype).codRestrict _ (fun x τ => by
    change (tensorS J τ).degree (a+1) ((twistModel m J).cube.d a x.val) =
      (twistModel m J).cube.d a x.val
    rw [← Cube.Hom.comm,x.property τ])

def tensorFixedComplex : CochainComplex (ModuleCat (R n m)) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of (R n m) (tensorFixedTerm m J (a+1)))
    (fun a => ModuleCat.ofHom (tensorFixedD m J (a+1))) (fun a => by
      rw [← ModuleCat.ofHom_comp,show tensorFixedD m J (a+1+1) ∘ₗ tensorFixedD m J (a+1) = 0
        from LinearMap.ext fun x => Subtype.ext ((twistModel m J).cube.d_d (a+1) x.val)]
      rfl)

def tensorFixedIso : tensorFixedComplex m J ≅ fixedComplex m J :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (tensorFixedEquiv m J (i+1)).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      dsimp only [tensorFixedComplex,fixedComplex,CochainComplex.of]
      rw [CochainComplex.of_d,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x =>
        Subtype.ext ((twistModel m J).forward.comm (i+1) x.val))

def tensorInvariantIso : tensorFixedComplex m J ≅ (plainModel m J).complex :=
  tensorFixedIso m J ≪≫ invariantIso m J ≪≫ (plainModel m J).chainIso.symm

end IsoComm.V19.Hilb.External

