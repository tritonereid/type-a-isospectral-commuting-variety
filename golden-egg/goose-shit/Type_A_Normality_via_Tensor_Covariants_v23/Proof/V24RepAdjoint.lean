import Proof.V24RepTwist
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Order

/-! # Positive forms compatible with the conjugate transpose

The adjoint of a tensor power matrix is the same tensor power of the
adjoint. This carries over to a determinant twist and to every submodule.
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

open scoped ComplexOrder
variable {ρ : Rep n W} {d r : ℕ}

abbrev Form (W : Type) [AddCommGroup W] [Module ℂ W] :=
  W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ

def adj (g : G n) : G n :=
  GeneralLinearGroup.mkOfDetNeZero g.valᴴ
    (by rw [det_conjTranspose,star_ne_zero]; exact g.det_ne_zero)

def Compatible (ρ : Rep n W) (B : Form W) : Prop :=
  ∀ (g : G n) (x y : W), B (ρ (adj g) x) y = B x (ρ g y)

def form (f : W →ₗ[ℂ] (Word n d → ℂ)) : Form W where
  toFun x :=
    { toFun y := star (f x) ⬝ᵥ f y
      map_add' y z := by rw [map_add,dotProduct_add]
      map_smul' c y := by rw [map_smul,dotProduct_smul,RingHom.id_apply] }
  map_add' x y := by
    ext z
    simp [add_dotProduct]
  map_smul' c x := by
    ext z
    simp [star_smul,smul_dotProduct]

lemma adj_power (g : G n) (d : ℕ) : (power (adj g).val d)ᴴ = power g.val d := by
  change (power g.valᴴ d)ᴴ = _
  ext
  simp [power_apply,star_prod]

lemma compatible {f : W →ₗ[ℂ] (Word n d → ℂ)} (hf : Twisted ρ r f) :
    Compatible ρ (form f) := by
  intro g x y
  change star (f (ρ (adj g) x)) ⬝ᵥ f y = star (f x) ⬝ᵥ f (ρ g y)
  apply mul_left_cancel₀ (pow_ne_zero r g.det_ne_zero)
  have e : star ((adj g).val.det ^ r) = g.val.det ^ r := by
    change star (g.valᴴ.det ^ r) = _
    rw [det_conjTranspose, star_pow, star_star]
  have he := congrArg star (hf (adj g) x)
  rw [star_mulVec, adj_power, star_smul, e] at he
  rw [← smul_eq_mul, ← smul_dotProduct, ← he, ← dotProduct_mulVec, hf, dotProduct_smul,
    smul_eq_mul]

lemma direct_add (A B : Form W) (ha : Compatible ρ A) (hb : Compatible ρ B) :
    Compatible ρ (A+B) := fun g x y => congrArg₂ (· + ·) (ha g x y) (hb g x y)

lemma positive [FiniteDimensional ℂ W] (h : IsRational ρ) (U : Submodule ℂ W) :
    ∃ B : Form W, Compatible ρ B ∧ (∀ x : W, 0 ≤ B x x) ∧
      ∀ x : W, x ∈ U → B x x = 0 → x = 0 := by
  by_cases ht : U = ⊥
  · subst U
    exact ⟨0,fun _ _ _ => rfl,fun _ => le_rfl,fun _ hx _ => hx⟩
  obtain ⟨x,hx,hx'⟩ := U.ne_bot_iff.mp ht
  obtain ⟨d,r,f,hf,he⟩ := separates h hx'
  have lt : U ⊓ LinearMap.ker f < U :=
    lt_of_le_not_ge inf_le_left (fun hu => he (LinearMap.mem_ker.mp (hu hx).2))
  obtain ⟨A,ha,hp,hd⟩ := positive h (U ⊓ LinearMap.ker f)
  refine ⟨A + form f,direct_add _ _ ha (compatible hf),
    fun y => add_nonneg (hp y) (dotProduct_star_self_nonneg (f y)),?_⟩
  intro y hy hz
  have eq := (add_eq_zero_iff_of_nonneg (hp y) (dotProduct_star_self_nonneg (f y))).mp hz
  exact hd y ⟨hy,LinearMap.mem_ker.mpr (dotProduct_star_self_eq_zero.mp eq.2)⟩ eq.1
termination_by finrank ℂ U
decreasing_by exact Submodule.finrank_lt_finrank_of_lt lt

end IsoComm.V23.RationalGL
