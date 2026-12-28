import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Pi

/-! # Base change of lattices containing a common multiple of each basis vector -/

noncomputable section
namespace IsoComm.V19.LocalBasis
open TensorProduct

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (A : Type*) [CommRing A] [Algebra R A] (c : M →ₗ[R] ι → R)

def coords : A ⊗[R] M →ₗ[A] ι → A :=
  LinearMap.liftBaseChange A (LinearMap.pi fun i =>
    (Algebra.linearMap R A).comp ((LinearMap.proj i).comp c))

lemma coords_tmul (a : A) (x : M) (i : ι) :
    coords A c (a ⊗ₜ[R] x) i = a * algebraMap R A (c x i) := rfl

variable [Fintype ι] [DecidableEq ι] (hc : Function.Injective c)
  (b : R) (x : ι → M) (hx : ∀ i j, c (x i) j = if i = j then b else 0)
include hc hx

lemma recombine (m : M) : b • m = ∑ i, c m i • x i := by
  apply hc
  funext j
  simp [map_sum,Finset.sum_apply,hx,mul_comm]

lemma recombine_tmul (u : A ⊗[R] M) :
    algebraMap R A b • u = ∑ i, coords A c u i • ((1 : A) ⊗ₜ[R] x i) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add,hx,hy,add_smul,Finset.sum_add_distrib]
  | tmul a m =>
    have he : algebraMap R A b • a ⊗ₜ[R] m = a ⊗ₜ[R] (b • m) := by
      rw [smul_tmul',← smul_tmul,smul_eq_mul,Algebra.smul_def]
    rw [he,recombine c hc b x hx m,tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_tmul,Algebra.smul_def,coords_tmul,smul_tmul',smul_eq_mul,mul_one,mul_comm]

theorem bijective (hb : IsUnit (algebraMap R A b)) : Function.Bijective (coords A c) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    apply hb.smul_eq_zero.mp
    rw [recombine_tmul A c hc b x hx,hu]
    simp
  · intro y
    obtain ⟨d,hd⟩ := hb.exists_left_inv
    refine ⟨∑ i, (y i * d) ⊗ₜ[R] x i,?_⟩
    funext j
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
    · rw [coords_tmul,hx,ite_eq_left rfl,mul_assoc,hd,mul_one]
    · intro i _ hij
      rw [coords_tmul,hx,ite_eq_right hij,map_zero,mul_zero]
    · simp

end IsoComm.V19.LocalBasis
