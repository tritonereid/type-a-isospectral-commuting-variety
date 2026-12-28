import Proof.V24RepPair

/-! # Applying complete reducibility and tensor separation to the normalization -/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W}

lemma sub_coeffs {U : Submodule ℂ W} (hU : Stable ρ U) :
    Coeffs (onSub hU) ⊆ U.subtype ⁻¹' Coeffs ρ := by
  rintro _ ⟨d,T,ht,i,j,rfl⟩
  refine ⟨d,fun i j => (T i j).val,?_,i,j,rfl⟩
  intro g a b
  have he := congrArg U.subtype (ht g a b)
  simp only [map_sum,map_smul] at he
  exact he

theorem span (h : IsRational ρ) (hc : Central ρ) :
    Submodule.span ℂ (Coeffs ρ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let U := cyclic ρ x
  have hU := cyclic_stable ρ x
  have : FiniteDimensional ℂ U := locally_finite h x
  have hs : Central (onSub hU) :=
    fun g t hg z => Subtype.ext (hc g t hg z.val)
  have le : Submodule.span ℂ (Coeffs (onSub hU)) ≤
      (Submodule.span ℂ (Coeffs ρ)).comap U.subtype :=
    Submodule.span_le.mpr fun _ hx => Submodule.subset_span (sub_coeffs hU hx)
  rw [span_finite (sub_rational h hU) hs] at le
  exact le (show (⟨x,cyclic_mem ρ x⟩ : U) ∈ (⊤ : Submodule ℂ U) by trivial)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] (α : Cov.Action n ℂ A)

def underlying : Rep n A where
  toFun g := (α g).toLinearMap
  map_one' := by ext x; simp
  map_mul' g k := by ext x; simp

lemma coeffs_entries : Coeffs (underlying α) ⊆ Cov.entries α := by
  rintro _ ⟨d,T,ht,i,j,rfl⟩
  refine ⟨d,⟨Matrix.of T,?_⟩,i,j,rfl⟩
  intro g
  ext a b
  have he := ht g a b
  simp only [Matrix.mul_apply, power_apply,Matrix.of_apply,AlgEquiv.mapMatrix_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, ← map_prod]
  simp only [Algebra.smul_def,mul_comm] at he
  exact he

end

open V19
attribute [local instance] V19.normAlg V19.normMod

theorem normalization (n : ℕ) :
    (∀ U : Submodule ℂ (Norm n), Stable (underlying (rho n)) U →
      ∃ V, Stable (underlying (rho n)) V ∧ IsCompl U V) ∧
    Submodule.span ℂ (matrixEntries n) = ⊤ := by
  have h : IsRational (underlying (rho n)) := rational_orbit
  have hc : Central (underlying (rho n)) := fixed_center n
  rw [entries_eq]
  exact ⟨fun _ hU => complete_reducibility h hU,
    top_unique ((span h hc).ge.trans (Submodule.span_mono (coeffs_entries _)))⟩

end IsoComm.V23.RationalGL
