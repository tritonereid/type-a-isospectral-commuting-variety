import Proof.V19CovFiberBase
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Rational affine generators under arbitrary field extension
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped nonZeroDivisors TensorProduct
open MvPolynomial
variable {F A ι : Type*} [Field F] [CommRing A] [Algebra F A]
variable (k : Type*) [Field k] [Algebra F k]

lemma tmul_regular {x : A} (h : x ∈ A⁰) : (1 : k) ⊗ₜ[F] x ∈ (k ⊗[F] A)⁰ := by
  apply mem_nonZeroDivisors_of_injective (f := Algebra.TensorProduct.comm F k A)
    (Algebra.TensorProduct.comm F k A).injective
  rw [Algebra.TensorProduct.comm_tmul]
  exact map_regular (A := A ⊗[F] k) h

variable [Algebra (MvPolynomial ι F) A] [IsScalarTower F (MvPolynomial ι F) A]

lemma dim_tensor [Finite ι] [Algebra.FiniteType (MvPolynomial ι F) A]
    (h : ∀ x : A, ∃ d a : MvPolynomial ι F, algebraMap (MvPolynomial ι F) A d ∈ A⁰ ∧
      algebraMap (MvPolynomial ι F) A d * x = algebraMap (MvPolynomial ι F) A a) :
    IsNoetherianRing (k ⊗[F] A) ∧
      ringKrullDim (k ⊗[F] A) ≤ (Nat.card ι : WithBot ℕ∞) := by
  obtain ⟨s,hs,he⟩ := Subalgebra.fg_def.mp
    (Algebra.FiniteType.out (R := MvPolynomial ι F) (A := A))
  let g := IsScalarTower.toAlgHom F (MvPolynomial ι F) A
  let : Algebra (MvPolynomial ι k) (k ⊗[F] A) := (scalarMap k g).toRingHom.toAlgebra
  let r : A →ₐ[F] k ⊗[F] A := Algebra.TensorProduct.includeRight
  have hg (a : MvPolynomial ι F) :
      algebraMap (MvPolynomial ι k) (k ⊗[F] A) (map (algebraMap F k) a) =
        r (algebraMap (MvPolynomial ι F) A a) :=
    scalarMap_map k g a
  have hh : Algebra.adjoin (MvPolynomial ι k) (r '' s) = ⊤ := by
    let C := Algebra.adjoin (MvPolynomial ι k) (r '' s)
    have hr (a : A) : r a ∈ C := by
      have ha : a ∈ Algebra.adjoin (MvPolynomial ι F) s := by rw [he]; exact Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem _ h => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ h)
      | algebraMap x => rw [← hg];exact C.algebraMap_mem _
      | add _ _ _ _ hx hy => rw [map_add];exact C.add_mem hx hy
      | mul _ _ _ _ hx hy => rw [map_mul];exact C.mul_mem hx hy
    apply top_unique
    intro x hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => exact C.add_mem hx hy
    | tmul c a =>
      have hc : algebraMap k (k ⊗[F] A) c ∈ C := by
        rw [← (scalarMap k g).commutes]
        exact C.algebraMap_mem _
      have hca := C.mul_mem hc (hr a)
      change ((c ⊗ₜ[F] (1 : A)) * ((1 : k) ⊗ₜ[F] a)) ∈ C at hca
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hca
      exact hca
  have hf := hs.image r
  have : Algebra.FiniteType (MvPolynomial ι k) (k ⊗[F] A) :=
    ⟨Subalgebra.fg_def.mpr ⟨_,hf,hh⟩⟩
  refine ⟨Algebra.FiniteType.isNoetherianRing (MvPolynomial ι k) _, ?_⟩
  have hd : ringKrullDim (MvPolynomial ι k) = (Nat.card ι : WithBot ℕ∞) := by
    rw [ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add]
  rw [← hd]
  apply generated_dim _ hf _ hh
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨d,a,h1,h2⟩ := h x
  refine ⟨map (algebraMap F k) d,map (algebraMap F k) a,?_,?_⟩
  · rw [hg]; exact tmul_regular k h1
  · rw [hg,hg,← map_mul,h2]

end IsoComm.V19.Hilb.Fiber
