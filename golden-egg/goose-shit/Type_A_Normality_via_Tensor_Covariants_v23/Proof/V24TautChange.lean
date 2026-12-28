import Proof.V19DepthGlueChange
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Descent of quotients of coordinate rings

The transition map on quotients is base change along any chart map
that takes the given ideal to the target ideal. The formula on
representatives also controls restriction along a larger ideal.
-/

noncomputable section
namespace IsoComm.V23.Taut.Q
open TensorProduct CategoryTheory V19.Hilb.Affine.Descent

variable {A B : Type} [CommRing A] [CommRing B] {I J : Ideal A} {K : Ideal B}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def jump (f : A →+* B) (h : I.map f = K) : (A ⧸ I) →ₛₗ[f] (B ⧸ K) where
  toFun := Ideal.quotientMap K f (Ideal.map_le_iff_le_comap.mp h.le)
  map_add' x y := map_add (Ideal.quotientMap K f (Ideal.map_le_iff_le_comap.mp h.le)) x y
  map_smul' p x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk K (f (p*a)) = Ideal.Quotient.mk K (f p * f a)
    rw [map_mul]

lemma jump_mk (f : A →+* B) (h : I.map f = K) (a : A) :
    jump f h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk K (f a) := rfl

def enlarge (h : I ≤ J) : (A ⧸ I) →ₗ[A] (A ⧸ J) :=
  I.mapQ J LinearMap.id h

lemma enlarge_mk (h : I ≤ J) (a : A) :
    enlarge h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J a := rfl

def baseChange [Algebra A B] (h : I.map (algebraMap A B) = K) :
    (B ⧸ K) ≃ₗ[B] (B ⊗[A] (A ⧸ I)) := by
  subst K
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv

theorem baseChange_mk [Algebra A B] (h : I.map (algebraMap A B) = K) (b : B) :
    baseChange h (Ideal.Quotient.mk K b) = b ⊗ₜ[A] (1 : A ⧸ I) := by
  subst K
  exact Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I b

theorem cartesian (f : A →+* B) (h : I.map f = K) :
    Extends (V := ModuleCat.of A (A ⧸ I)) (W := ModuleCat.of B (B ⧸ K))
      (CommRingCat.ofHom f) (jump f h) := by
  apply (extends_iff _).mpr
  let := f.toAlgebra
  have h' : I.map (algebraMap A B) = K := h
  refine ⟨(baseChange h').symm,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply (baseChange h').injective
  rw [LinearEquiv.apply_symm_apply,jump_mk,baseChange_mk]
  have e : Ideal.Quotient.mk I a = a • (1 : A ⧸ I) := by
    rw [Algebra.smul_def,mul_one]
    rfl
  change (1 : B) ⊗ₜ[A] (Ideal.Quotient.mk I a) = algebraMap A B a ⊗ₜ[A] (1 : A ⧸ I)
  rw [e,← smul_tmul,Algebra.smul_def,mul_one]

end IsoComm.V23.Taut.Q
