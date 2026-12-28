import Proof.V24RepDegree

/-! # Embedding irreducible rational representations in twisted tensor powers

The action on word coordinates is the tensor power of the standard
action times the inverse of the indicated determinant power.
-/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W} {d : ℕ}

def Twisted (ρ : Rep n W) (r : ℕ) (f : W →ₗ[ℂ] (Word n d → ℂ)) : Prop :=
  ∀ (g : G n) (x : W),
    (power g.val d).mulVec (f x) = g.val.det ^ r • f (ρ g x)

def tabulate (Q : (Fin d → Mat n ℂ) →ₘₗ[ℂ] Dual ℂ W) (c : Word n d) :
    W →ₗ[ℂ] (Word n d → ℂ) := LinearMap.pi fun w => values Q c w

lemma tabulate_law {r : ℕ} (F : Mat n ℂ → Dual ℂ W)
    (law : ∀ (g : G n) (M : Mat n ℂ), F (M * g.val) = detDual ρ r g (F M))
    (Q : (Fin d → Mat n ℂ) →ₘₗ[ℂ] Dual ℂ W)
    (hQ : Polar.Represents (fun M => F Mᵀ) Q) (c : Word n d) :
    Twisted ρ r (tabulate Q c) := by
  intro g x
  have h (M : Mat n ℂ) : F (g.valᵀ * M)ᵀ = detDual ρ r g (F Mᵀ) := by
    rw [transpose_mul,transpose_transpose,law]
  funext w
  have e := values_law Q g.valᵀ (detDual ρ r g)
    (hQ.natural (LinearMap.mulLeft ℂ g.valᵀ) _ h) c w
  have a := LinearMap.congr_fun e x
  rw [LinearMap.sum_apply] at a
  exact a

theorem separates [FiniteDimensional ℂ W] (h : IsRational ρ) {x : W} (hx : x ≠ 0) :
    ∃ (d r : ℕ) (f : W →ₗ[ℂ] (Word n d → ℂ)), Twisted ρ r f ∧ f x ≠ 0 := by
  obtain ⟨φ,hφ⟩ : ∃ φ : Dual ℂ W, φ x ≠ 0 := by
    by_contra! he
    exact hx (dual_ext (k:=ℂ) fun l => (he l).trans (map_zero l).symm)
  obtain ⟨r,F,hF,hf,law⟩ := coefficients h φ
  have h₁ : (fun M => F Mᵀ) 1 x ≠ 0 := by
    have he : F 1 = φ := by
      have he' := hf 1
      simp [detDual] at he'
      exact he'
    simpa only [transpose_one,he] using hφ
  have ht : Regular ℂ (fun M => F Mᵀ) :=
    hF.pre (Matrix.transposeLinearEquiv _ _ ℂ ℂ).toLinearMap
  obtain ⟨d,Q,hQ,he⟩ := some_degree ht x h₁
  rw [diag_eq_sum,LinearMap.sum_apply] at he
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨d,r,tabulate Q w,tabulate_law F law Q hQ w,fun hh => hw (congrFun hh w)⟩

lemma stable_kernel {r : ℕ} {f : W →ₗ[ℂ] (Word n d → ℂ)} (hf : Twisted ρ r f) :
    Stable ρ (LinearMap.ker f) := by
  intro g x hx
  have hz := hf g x
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hx,Matrix.mulVec_zero] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ g.det_ne_zero)

theorem embedding [FiniteDimensional ℂ W] (h : IsRational ρ) (hs : Irreducible ρ) :
    ∃ (d r : ℕ) (f : W →ₗ[ℂ] (Word n d → ℂ)), Twisted ρ r f ∧ Function.Injective f := by
  have := hs.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨d,r,f,hf,he⟩ := separates h hx
  refine ⟨d,r,f,hf,LinearMap.ker_eq_bot.mp ?_⟩
  exact (hs.2 _ (stable_kernel hf)).resolve_right fun H =>
    he (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [H]; trivial))

end IsoComm.V23.RationalGL
