import Proof.V24RepTransposed

/-! # The trace pairing in the tensor word bases -/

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

def TensorLaw (ρ : Rep n W) (T : Word n d → Word n d → W) : Prop :=
  ∀ (g : G n) (i j : Word n d),
    (∑ k, power g.val d i k • ρ g (T k j)) = ∑ k, power g.val d k j • T i k

def Coeffs (ρ : Rep n W) : Set W :=
  {x | ∃ (d : ℕ) (T : Word n d → Word n d → W), TensorLaw ρ T ∧
    ∃ i j, T i j = x}

variable [FiniteDimensional ℂ W]
variable (F : Dual ℂ W →ₗ[ℂ] Tensor n d ℂ)

def traceCoefficients (i j : Word n d) : W :=
  (Module.evalEquiv ℂ W).symm ((Matrix.entryLinearMap ℂ ℂ j i).comp F)

lemma evaluate (φ : Dual ℂ W) (i j : Word n d) :
    φ (traceCoefficients F i j) = F φ j i :=
  Module.apply_evalEquiv_symm_apply ℂ W φ _

lemma tr_involutive (g : G n) : tr (tr g) = g := Units.ext (transpose_transpose _)

lemma transpose_power (g : G n) (d : ℕ) :
    power (tr g).val d = (power g.val d)ᵀ := rfl

lemma trace_action (g : G n) (φ : Dual ℂ W) (i j : Word n d) :
    φ (ρ g (traceCoefficients F i j)) =
      F (transposeDual ρ (tr g) φ) j i := by
  rw [← evaluate]
  change _ = φ (ρ (tr (tr g)) _)
  rw [tr_involutive]

theorem trace_pairing :
    Conjugation (transposeDual ρ) F ↔ TensorLaw ρ (traceCoefficients F) := by
  have eq (g : G n) (φ : Dual ℂ W) (i j : Word n d) :
      (∑ k, power g.val d i k * φ (ρ g (traceCoefficients F k j))) =
        (F (transposeDual ρ (tr g) φ) * power (tr g).val d) j i := by
    rw [Matrix.mul_apply,transpose_power]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_action,transpose_apply,mul_comm]
  have eq' (g : G n) (φ : Dual ℂ W) (i j : Word n d) :
      (∑ k, power g.val d k j * φ (traceCoefficients F i k)) =
        (power (tr g).val d * F φ) j i := by
    rw [Matrix.mul_apply,transpose_power]
    simp only [evaluate,transpose_apply]
  constructor
  · intro h g i j
    apply dual_ext (k:=ℂ)
    intro φ
    simp only [map_sum,map_smul,smul_eq_mul,eq,eq']
    rw [h (tr g) φ]
  · intro h g φ
    ext j i
    have e := congrArg φ (h (tr g) i j)
    simp only [map_sum,map_smul,smul_eq_mul,eq,eq',tr_involutive] at e
    exact e.symm

theorem span_finite (h : IsRational ρ) (hc : Central ρ) :
    Submodule.span ℂ (Coeffs ρ) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff,eq_bot_iff]
  intro φ hφ
  change φ = 0
  by_contra hne
  obtain ⟨d,M,hm,he⟩ := dual_test h hc hne
  apply he
  ext j i
  rw [← evaluate]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _
    (Submodule.subset_span ⟨d,_,(trace_pairing M).mp hm,i,j,rfl⟩)

end IsoComm.V23.RationalGL
