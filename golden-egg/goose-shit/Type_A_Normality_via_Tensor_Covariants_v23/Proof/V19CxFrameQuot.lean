import Proof.V19CxFrameNatural
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Scalar extension and localization of plane quotients
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct
variable (B : Type*) [CommRing B] [Algebra T B]

abbrev baseIdeal (I : Ideal (Plane T)) : Ideal (Plane B) :=
  I.map (MvPolynomial.map (algebraMap T B))

lemma right_extend (I : Ideal (Plane T)) :
    baseIdeal B I = (I.map (Algebra.TensorProduct.includeRightRingHom (A:=B) (R:=T))).map
      ((MvPolynomial.algebraTensorAlgEquiv T B : B ⊗[T] Plane T ≃ₐ[B] Plane B) : _ →+* _) := by
  rw [Ideal.map_map]
  apply congrArg (fun e => I.map e)
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap T B) p =
    MvPolynomial.algebraTensorAlgEquiv T B (1 ⊗ₜ[T] p)
  rw [algebraTensorAlgEquiv_tmul,one_smul]

def quotientExtend (I : Ideal (Plane T)) :
    B ⊗[T] (Plane T ⧸ I) ≃ₐ[B] Plane B ⧸ baseIdeal B I :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R:=T) B (Plane T) B I).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv T B) (right_extend B I))

lemma quotientExtend_mk (I : Ideal (Plane T)) (f : Plane T) :
    quotientExtend B I (1 ⊗ₜ[T] Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap T B) f) := by
  change Ideal.Quotient.mk _ (MvPolynomial.algebraTensorAlgEquiv T B (1 ⊗ₜ[T] f)) = _
  rw [algebraTensorAlgEquiv_tmul,one_smul]

variable (W : Submonoid T) (M : Type*) [AddCommGroup M] [Module T M]

def toFractionTensor : Localization W ⊗[T] M ≃ₗ[Localization W] LocalizedModule W M :=
  ((isLocalizedModule_iff_isBaseChange W (Localization W)
    (LocalizedModule.mkLinearMap W M)).mp inferInstance).equiv

lemma toFractionTensor_tmul (x : M) (r : Localization W) :
    toFractionTensor W M (r ⊗ₜ[T] x) = r • LocalizedModule.mk x (1:W) :=
  IsBaseChange.equiv_tmul _ _ _

def quotientLinear (I : Ideal (Plane T)) :
    B ⊗[T] (Plane T ⧸ I) ≃ₗ[B] Plane B ⧸ baseIdeal B I where
  toFun := quotientExtend B I
  invFun := (quotientExtend B I).symm
  map_add' x y := map_add (quotientExtend B I) x y
  map_smul' r x := map_smul (quotientExtend B I) r x
  left_inv x := (quotientExtend B I).symm_apply_apply x
  right_inv x := (quotientExtend B I).apply_symm_apply x

def quotientLoc (I : Ideal (Plane T)) :
    LocalizedModule W (Plane T ⧸ I) ≃ₗ[Localization W]
      Plane (Localization W) ⧸ baseIdeal (Localization W) I :=
  (toFractionTensor W _).symm.trans (quotientLinear (Localization W) I)

def vectorLoc (m : ℕ) :
    LocalizedModule W (Fin m → T) ≃ₗ[Localization W] Fin m → Localization W :=
  (toFractionTensor W _).symm.trans (piScalarRight T (Localization W) (Localization W) _)

lemma quotientLoc_mk (I : Ideal (Plane T)) (f : Plane T) :
    quotientLoc W I (LocalizedModule.mk (Ideal.Quotient.mk I f) (1:W)) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap T (Localization W)) f) := by
  rw [quotientLoc,LinearEquiv.trans_apply,
    show LocalizedModule.mk (Ideal.Quotient.mk I f) (1:W) =
      toFractionTensor W _ (1 ⊗ₜ[T] Ideal.Quotient.mk I f) by rw [toFractionTensor_tmul,one_smul],
    LinearEquiv.symm_apply_apply]
  exact quotientExtend_mk _ _ _

lemma vectorLoc_mk (w : Fin m → T) :
    vectorLoc W m (LocalizedModule.mk w (1:W)) = algebraMap T (Localization W) ∘ w := by
  rw [vectorLoc,LinearEquiv.trans_apply,
    show LocalizedModule.mk w (1:W) = toFractionTensor W _ (1 ⊗ₜ[T] w)
      by rw [toFractionTensor_tmul,one_smul],LinearEquiv.symm_apply_apply]
  funext j
  change w j • (1 : Localization W) = _
  rw [Algebra.smul_def,mul_one]
  rfl

end IsoComm.V19.Hilb.Frame

