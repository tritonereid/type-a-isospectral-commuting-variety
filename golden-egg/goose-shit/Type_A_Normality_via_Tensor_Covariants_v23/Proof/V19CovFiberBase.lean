import Proof.V19CovFiberRat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Flat coordinate constraints after field extension

The regularity argument for successive coordinate differences takes place
in a polynomial ring over the new field. Flatness then transports the
regular elements through every partial quotient.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped nonZeroDivisors TensorProduct
open MvPolynomial
variable {F B A : Type*} [CommRing F] [CommRing B] [CommRing A]

lemma map_regular [Algebra B A] [Module.Flat B A] {b : B} (h : b ∈ B⁰) :
    algebraMap B A b ∈ A⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  have h' := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) h
  intro a ha
  apply h'
  change b • a = b • (0 : A)
  rw [Algebra.smul_def,smul_zero,ha]

lemma flat_regular (f : B →+* A) (hf : f.Flat) (I : Ideal B) {u : B}
    (hu : Ideal.Quotient.mk I u ∈ (B ⧸ I)⁰) :
    Ideal.Quotient.mk (Ideal.map f I) (f u) ∈ (A ⧸ Ideal.map f I)⁰ := by
  let : Algebra B A := f.toAlgebra
  have : Module.Flat B A := hf
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  apply mem_nonZeroDivisors_of_injective (f := e) e.injective
  change e (Ideal.Quotient.mk _ (algebraMap B A u)) ∈ _
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact map_regular (A := (B ⧸ I) ⊗[B] A) hu

variable {k ι : Type*} [Field k]

lemma coord_regular [CharZero k] [Finite ι] (c : ι → k) (T : Finset ι) {i : ι}
    (h : i ∉ T) :
    Ideal.Quotient.mk (cut ⊥ (fun j => X j - C (c j)) T) (X i - C (c i)) ∈
      (MvPolynomial ι k ⧸ cut ⊥ (fun j => X j - C (c j)) T)⁰ := by
  classical
  apply transverse_mod _ (pderiv i)
  · apply cut_stable
    · intro a ha
      rw [Ideal.mem_bot.mp ha,map_zero]
      exact Ideal.zero_mem _
    · intro j hj
      rw [map_sub,pderiv_X_of_ne (show j ≠ i by rintro rfl; exact h hj),pderiv_C,sub_zero]
      exact Ideal.zero_mem _
  · rw [map_sub,pderiv_X,Pi.single_eq_same,pderiv_C,sub_zero,sub_self]
    exact Ideal.zero_mem _

lemma flat_coord_dim [CharZero k] [Finite ι] (f : MvPolynomial ι k →+* A) (hf : f.Flat)
    (c : ι → k) (S : Finset ι) :
    ringKrullDim (A ⧸ cut ⊥ (fun j => f (X j - C (c j))) S) + S.card ≤ ringKrullDim A := by
  refine le_trans (cut_dim ⊥ _ S ?_) (ringKrullDim_quotient_le _)
  intro T _ i _ hi
  have hr := flat_regular f hf _ (coord_regular c T hi)
  rw [cut,Ideal.map_sup,Ideal.map_bot,Ideal.map_span,Set.image_image] at hr
  exact hr

variable (k) [Algebra F k] [Algebra F A]

def scalarMap (g : MvPolynomial ι F →ₐ[F] A) : MvPolynomial ι k →ₐ[k] k ⊗[F] A :=
  (Algebra.TensorProduct.lTensor k g).comp (algebraTensorAlgEquiv F k).symm.toAlgHom

lemma scalarMap_map (g : MvPolynomial ι F →ₐ[F] A) (a : MvPolynomial ι F) :
    scalarMap k g (map (algebraMap F k) a) = 1 ⊗ₜ[F] g a := by
  change Algebra.TensorProduct.lTensor (S := k) k g
    ((algebraTensorAlgEquiv F k).symm (map (algebraMap F k) a)) = _
  rw [algebraTensorAlgEquiv_symm_map]
  exact Algebra.TensorProduct.map_tmul _ _ _ _

lemma scalarMap_X (g : MvPolynomial ι F →ₐ[F] A) (i : ι) :
    scalarMap k g (X i) = 1 ⊗ₜ[F] g (X i) := by
  simpa only [map_X] using scalarMap_map k g (X i)

lemma scalarMap_flat {g : MvPolynomial ι F →ₐ[F] A} (hg : g.Flat) :
    (scalarMap k g).Flat :=
  (RingHom.Flat.of_bijective (f := (algebraTensorAlgEquiv F k (σ := ι)).symm.toRingEquiv.toRingHom)
    (algebraTensorAlgEquiv F k).symm.bijective).comp
      (RingHom.Flat.lTensor (S := k) k hg)

end IsoComm.V19.Hilb.Fiber
