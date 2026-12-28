import Proof.V24RepGlobal

/-! # Duality using the transpose antiautomorphism -/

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

abbrev tr (g : G n) := (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop

def transposeDual (ρ : Rep n W) : Rep n (Dual ℂ W) where
  toFun g := (ρ (tr g)).dualMap
  map_one' := by
    ext φ x
    simp [tr]
  map_mul' g k := by
    ext φ x
    simp [tr]

lemma transpose_rational [FiniteDimensional ℂ W] (h : IsRational ρ) :
    IsRational (transposeDual ρ) := by
  intro φ
  obtain ⟨r,F,hF,hf⟩ := dual_orbit h φ
  refine ⟨r,_,hF.pre (Matrix.transposeLinearEquiv _ _ ℂ ℂ).toLinearMap,?_⟩
  intro g
  have e := hf (tr g)
  change F g.valᵀ = g.valᵀ.det ^ r • (ρ (tr g)).dualMap φ at e
  rw [det_transpose] at e
  exact e

lemma transpose_central (h : Central ρ) : Central (transposeDual ρ) := by
  intro g t ht φ
  ext x
  change φ (ρ (tr g) x) = φ x
  rw [h (tr g) t (by change g.valᵀ = _; rw [ht,transpose_smul,transpose_one])]

lemma dual_test [FiniteDimensional ℂ W] (h : IsRational ρ) (hc : Central ρ)
    {φ : Dual ℂ W} (hp : φ ≠ 0) :
    ∃ (d : ℕ) (F : Dual ℂ W →ₗ[ℂ] Tensor n d ℂ),
      Conjugation (transposeDual ρ) F ∧ F φ ≠ 0 := by
  obtain ⟨d,r,f,hf,he⟩ := separates (transpose_rational h) hp
  obtain rfl := weight (transpose_central hc) hf φ he
  obtain ⟨Ω,b,hb,hΩ⟩ := exists_det_tensor (k:=ℂ) n r
  refine ⟨n*r,balance f Ω,balance_law hf hΩ,?_⟩
  intro hz
  apply he
  funext i
  have hi : f φ i * Ω b = 0 := congrArg (fun M : Tensor n (n*r) ℂ => M i b) hz
  exact (mul_eq_zero.mp hi).resolve_right hb

end IsoComm.V23.RationalGL
