import Proof.V24RepTwist

/-! # Scalar weights and the determinant tensor -/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W} {d r : ℕ}

lemma scalar_power (t : ℂ) :
    power (t • (1 : Mat n ℂ)) d = t^d • (1 : Tensor n d ℂ) := by
  rw [← power_one n d]
  ext i j
  simp only [power_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem weight (hc : Central ρ) {f : W →ₗ[ℂ] (Word n d → ℂ)}
    (hf : Twisted ρ r f) (x : W) (hx : f x ≠ 0) : d = n*r := by
  let g : G n := GeneralLinearGroup.mkOfDetNeZero ((2:ℂ) • (1 : Mat n ℂ)) (by rw [det_smul]; simp)
  have h : g.val = (2 : ℂ) • (1 : Mat n ℂ) := rfl
  have he := hf g x
  rw [hc g 2 h,h,scalar_power,smul_mulVec,one_mulVec,det_smul,det_one,mul_one,
    Fintype.card_fin,← pow_mul] at he
  have eq : (2:ℂ)^d = 2^(n*r) := smul_left_injective ℂ hx he
  apply (pow_right_strictMono₀ (show 1 < (2:ℝ) by norm_num)).injective
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using eq)

def balance (f : W →ₗ[ℂ] (Word n d → ℂ)) (Ω : Word n d → ℂ) :
    W →ₗ[ℂ] Tensor n d ℂ where
  toFun x := Matrix.of (fun i j => f x i * Ω j)
  map_add' x y := by ext; simp [add_mul]
  map_smul' a x := by ext; simp [mul_assoc]

lemma balance_inj {f : W →ₗ[ℂ] (Word n d → ℂ)} (hf : Function.Injective f)
    {Ω : Word n d → ℂ} {b : Word n d} (hb : Ω b ≠ 0) :
    Function.Injective (balance f Ω) := by
  intro x y h
  apply hf
  funext i
  exact mul_right_cancel₀ hb (congrArg (fun M : Tensor n d ℂ => M i b) h)

def Conjugation (ρ : Rep n W) (F : W →ₗ[ℂ] Tensor n d ℂ) : Prop :=
  ∀ (g : G n) (x : W), power g.val d * F x = F (ρ g x) * power g.val d

lemma balance_law {f : W →ₗ[ℂ] (Word n (n*r) → ℂ)} (hf : Twisted ρ r f)
    {Ω : Word n (n*r) → ℂ}
    (hΩ : ∀ M v, (∑ u, power M (n*r) v u * Ω u) = M.det^r * Ω v) :
    Conjugation ρ (balance f Ω) := by
  intro g x
  ext i j
  have he : (∑ a, power g.val (n*r) i a * f x a) = g.val.det^r * f (ρ g x) i :=
    congrFun (hf g x) i
  have ht := hΩ g.valᵀ j
  rw [det_transpose] at ht
  have hsum : (∑ a, Ω a * power g.val (n*r) a j) = g.val.det^r * Ω j := by
    simp_rw [mul_comm (Ω _)]
    exact ht
  simp only [Matrix.mul_apply, balance, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  simp_rw [← mul_assoc _ _ (Ω j), mul_assoc (f (ρ g x) i)]
  rw [← Finset.sum_mul,← Finset.mul_sum,he,hsum]
  ring

theorem untwist {f : W →ₗ[ℂ] (Word n (n*r) → ℂ)} (hf : Twisted ρ r f)
    (h : Function.Injective f) :
    ∃ F : W →ₗ[ℂ] Tensor n (n*r) ℂ, Conjugation ρ F ∧ Function.Injective F := by
  obtain ⟨Ω,b,hb,hΩ⟩ := exists_det_tensor (k:=ℂ) n r
  exact ⟨balance f Ω,balance_law hf hΩ,balance_inj h hb⟩

theorem pgl [FiniteDimensional ℂ W] (h : IsRational ρ) (hc : Central ρ)
    (hs : Irreducible ρ) :
    ∃ (r : ℕ) (F : W →ₗ[ℂ] Tensor n (n*r) ℂ),
      Conjugation ρ F ∧ Function.Injective F := by
  obtain ⟨d,r,f,hf,hi⟩ := embedding h hs
  have := hs.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain rfl := weight hc hf x (fun he => hx (hi (he.trans (map_zero f).symm)))
  exact ⟨r,untwist hf hi⟩

end IsoComm.V23.RationalGL
