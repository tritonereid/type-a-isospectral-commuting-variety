import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tensor products of reduced algebras over an algebraically closed field

For a finite type algebra, evaluate at every rational point and then
separate coefficients using a basis of the other factor. Flatness reduces
the general case to finitely generated subalgebras.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open TensorProduct
open scoped Classical

variable {k T B : Type} [Field k] [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]

lemma detect_rational [IsAlgClosed k] [IsReduced T] [Algebra.FiniteType k T] (x : T)
    (h : ∀ f : T →ₐ[k] k, f x = 0) : x = 0 := by
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A:=k)
  apply Ideal.mem_bot.mp
  rw [← Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot (R:=T)),Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro J ⟨_,hJ⟩
  have : J.IsMaximal := hJ
  let : Field (T ⧸ J) := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing k (T ⧸ J)
  let f : (T ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply f.injective
  rw [map_zero]
  exact h (f.comp (Ideal.Quotient.mkₐ k J))

def specialize (B : Type) [CommRing B] [Algebra k B] (f : T →ₐ[k] k) :
    T ⊗[k] B →ₐ[k] B :=
  (Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map f (AlgHom.id k B))

lemma coeff_specialize {ι : Type} (b : Module.Basis ι k B)
    (f : T →ₐ[k] k) (z : T ⊗[k] B) (i : ι) :
    f ((b.baseChange T).repr z i) = b.repr (specialize B f z) i := by
  induction z with
  | tmul x y =>
    have h : specialize B f (x ⊗ₜ[k] y) = f x • y := Algebra.TensorProduct.lid_tmul _ _
    rw [h,Module.Basis.baseChange_repr_tmul,map_smul,map_smul,smul_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  | add x y hx hy => simp only [map_add,add_apply,hx,hy]

theorem tensor_reduced_finite [IsAlgClosed k] [IsReduced T] [IsReduced B]
    [Algebra.FiniteType k T] : IsReduced (T ⊗[k] B) := by
  constructor
  intro z hz
  let b := Module.Free.chooseBasis k B
  apply (b.baseChange T).ext_elem
  intro i
  rw [map_zero,zero_apply]
  apply detect_rational (k:=k)
  intro f
  rw [coeff_specialize,(hz.map (specialize B f)).eq_zero,map_zero,zero_apply]

theorem tensor_reduced [IsAlgClosed k] [IsReduced T] [IsReduced B] :
    IsReduced (T ⊗[k] B) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro A hA
  have := A.fg_iff_finiteType.mp hA
  have : IsReduced A := isReduced_of_injective A.val Subtype.val_injective
  have : IsReduced (A ⊗[k] T) := tensor_reduced_finite
  exact isReduced_of_injective _ (Algebra.TensorProduct.comm k T A).injective

end IsoComm.V19.Hilb.Punctual
