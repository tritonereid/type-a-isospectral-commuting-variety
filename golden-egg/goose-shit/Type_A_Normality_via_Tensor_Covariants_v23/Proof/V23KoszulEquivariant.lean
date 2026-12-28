import Proof.V23KoszulAction
import Proof.V23KoszulPolynomial

/-! # The invariant Koszul resolution with dual tensor coefficients -/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {D P Q G : Type} [CommRing D] [CommRing P] [Algebra D P]
  [CommRing Q] [Algebra D Q] [Group G]

section Action
variable (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q))

/-- The contragredient action on the first factor is essential. -/
def coeffAction : Representation D G (Coeff D P Q) where
  toFun g := TensorProduct.map (ρ g⁻¹).toLinearMap.dualMap (τ g).toLinearMap
  map_one' := by
    rw [inv_one,map_one,map_one]
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    rfl
  map_mul' g h := by
    rw [mul_inv_rev,map_mul,map_mul]
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    rfl

lemma coeffAction_tmul (g : G) (l : Module.Dual D P) (q : Q) :
    coeffAction ρ τ g (l ⊗ₜ[D] q) =
      (l.comp (ρ g⁻¹).toLinearMap) ⊗ₜ[D] (τ g q) := rfl

end Action

variable {k ι : Type} [CommRing k] [Algebra k P] [Algebra k Q]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q)) [MulAction G ι]
  (hρ : ∀ (g : G) (i : ι), ρ g (X (MvPolynomial.X i)) = X (MvPolynomial.X (g • i)))
  (hτ : ∀ (g : G) (i : ι), τ g (Y (MvPolynomial.X i)) = Y (MvPolynomial.X (g • i)))

include hρ hτ in
lemma equivariant_delta (g : G) (i : ι) (m : Coeff D P Q) :
    coeffAction ρ τ g (delta D X Y i m) = delta D X Y (g • i) (coeffAction ρ τ g m) := by
  suffices h : (coeffAction ρ τ g).comp (delta D X Y i) =
      (delta D X Y (g • i)).comp (coeffAction ρ τ g) from DFunLike.congr_fun h m
  refine coeff_ext D P Q (N := Coeff D P Q) ?_
  intro l q
  have hl : (l.comp (Algebra.lmul D P (X (MvPolynomial.X i)))).comp (ρ g⁻¹).toLinearMap =
      (l.comp (ρ g⁻¹).toLinearMap).comp (Algebra.lmul D P (X (MvPolynomial.X (g • i)))) := by
    ext p
    change l (X (MvPolynomial.X i) * ρ g⁻¹ p) = l (ρ g⁻¹ (X (MvPolynomial.X (g • i)) * p))
    rw [map_mul (ρ g⁻¹),hρ,inv_smul_smul]
  simp only [LinearMap.comp_apply,delta,LinearMap.sub_apply,map_sub,left_tmul,
    right_tmul,coeffAction_tmul,hl,map_mul,hτ]

variable [Fintype ι] [DecidableEq ι]

/-- Differential on simultaneous invariants. -/
abbrev equivDiff (q : ℕ) :=
  fixedDiff (coeffAction ρ τ) (delta D X Y) (equivariant_delta X Y ρ τ hρ hτ) q

variable [Fintype G] [Invertible (Fintype.card G : D)] [IsNoetherianRing D]
  [Module.Finite D P] [Module.Projective D P] [Module.Finite D Q] [Module.Projective D Q]
  [Algebra k D] [IsScalarTower k D P] [IsScalarTower k D Q]

theorem invariant_exact {S : Type} (r : S → MvPolynomial ι k) (a b : S → D)
    (ha : ∀ s, X (r s) = algebraMap D P (a s))
    (hb : ∀ s, Y (r s) = algebraMap D Q (b s))
    (hdepth : (Fintype.card ι : ℕ∞) ≤
      (Ideal.span (Set.range (fun s => a s - b s))).depth (ModuleCat.of D D)) (q : ℕ) :
    Function.Exact (equivDiff X Y ρ τ hρ hτ (q+1)) (equivDiff X Y ρ τ hρ hτ q) :=
  fixed_exact _ _ _ q (polynomial_exact D X Y r a b ha hb hdepth q)

end IsoComm.V23.Koszul
