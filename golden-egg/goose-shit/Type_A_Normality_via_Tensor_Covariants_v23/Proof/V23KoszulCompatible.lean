import Proof.V23KoszulEquivariant
import Proof.V23KoszulCokernel

/-!
# The invariant cokernel represents equivariant, balanced maps

The first relation is balancing over the polynomial ring, initially on
coordinates. The second is equivariance, with the inverse on the dual
factor moved across the equation.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

variable (D : Type) [CommRing D] (P Q N : Type)
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q] [AddCommGroup N] [Module D N]

def coeffCurry :
    (Coeff D P Q →ₗ[D] N) ≃ₗ[D] (Q →ₗ[D] Module.Dual D P →ₗ[D] N) where
  toFun f := (TensorProduct.curry (show Module.Dual D P ⊗[D] Q →ₗ[D] N from f)).flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F := TensorProduct.lift F.flip
  left_inv _ := coeff_ext D P Q fun _ _ => rfl
  right_inv _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

variable {P Q N}

lemma coeffCurry_apply (f : Coeff D P Q →ₗ[D] N) (q : Q) (l : Module.Dual D P) :
    coeffCurry D P Q N f q l = f (l ⊗ₜ[D] q) := rfl

lemma coeffCurry_symm (F : Q →ₗ[D] Module.Dual D P →ₗ[D] N) (q : Q) (l : Module.Dual D P) :
    (coeffCurry D P Q N).symm F (l ⊗ₜ[D] q) = F q l := rfl

variable {k ι G : Type} [CommRing k] [Algebra k P] [Algebra k Q] [Group G]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q))

def Compatible (N : Type) [AddCommGroup N] [Module D N] :
    Submodule D (Q →ₗ[D] Module.Dual D P →ₗ[D] N) :=
  (relations (coeffAction ρ τ) (delta D X Y) N).comap (coeffCurry D P Q N).symm.toLinearMap

lemma dual_cancel (g : G) (l : Module.Dual D P) :
    (l.comp (ρ g).toLinearMap).comp (ρ g⁻¹).toLinearMap = l := by
  ext p
  change l (ρ g (ρ g⁻¹ p)) = l p
  rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem mem_compatible (F : Q →ₗ[D] Module.Dual D P →ₗ[D] N) :
    F ∈ Compatible D X Y ρ τ N ↔
      (∀ i q l, F (Y (MvPolynomial.X i) * q) l =
        F q (l.comp (Algebra.lmul D P (X (MvPolynomial.X i))))) ∧
      (∀ g q l, F (τ g q) l = F q (l.comp (ρ g).toLinearMap)) := by
  let f := (coeffCurry D P Q N).symm F
  change ((∀ i m, f (delta D X Y i m) = 0) ∧
    (∀ g m, f (coeffAction ρ τ g m) = f m)) ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i q l
      have h := h₁ i (l ⊗ₜ[D] q)
      rw [delta,LinearMap.sub_apply,left_tmul,right_tmul,map_sub,sub_eq_zero] at h
      exact h.symm
    · intro g q l
      have h := h₂ g ((l.comp (ρ g).toLinearMap) ⊗ₜ[D] q)
      rw [coeffAction_tmul,dual_cancel] at h
      exact h
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i m
      suffices h : f.comp (delta D X Y i) = 0 from DFunLike.congr_fun h m
      refine coeff_ext D P Q ?_
      intro l q
      rw [LinearMap.comp_apply,delta,LinearMap.sub_apply,left_tmul,right_tmul,
        map_sub,LinearMap.zero_apply,sub_eq_zero]
      exact (h₁ i q l).symm
    · intro g m
      suffices h : f.comp (coeffAction ρ τ g) = f from DFunLike.congr_fun h m
      refine coeff_ext D P Q ?_
      intro l q
      rw [LinearMap.comp_apply,coeffAction_tmul]
      change F (τ g q) (l.comp (ρ g⁻¹).toLinearMap) = F q l
      have h := dual_cancel D ρ g⁻¹ l
      rw [inv_inv] at h
      rw [h₂,h]

def curryCompatible (N : Type) [AddCommGroup N] [Module D N] :
    relations (coeffAction ρ τ) (delta D X Y) N ≃ₗ[D] Compatible D X Y ρ τ N :=
  ((coeffCurry D P Q N).symm.ofSubmodule' _).symm

variable [MulAction G ι] [Fintype ι] [DecidableEq ι]
  (hρ : ∀ (g : G) (i : ι), ρ g (X (MvPolynomial.X i)) = X (MvPolynomial.X (g • i)))
  (hτ : ∀ (g : G) (i : ι), τ g (Y (MvPolynomial.X i)) = Y (MvPolynomial.X (g • i)))

abbrev invariantH := Hzero (coeffAction ρ τ) (delta D X Y) (equivariant_delta X Y ρ τ hρ hτ)

variable [Fintype G] [Invertible (Fintype.card G : D)]

def invariantEquiv (N : Type) [AddCommGroup N] [Module D N] :
    (invariantH D X Y ρ τ hρ hτ →ₗ[D] N) ≃ₗ[D] Compatible D X Y ρ τ N :=
  (presentationEquiv _ _ _ N).trans (curryCompatible D X Y ρ τ N)

lemma invariantEquiv_apply (f : invariantH D X Y ρ τ hρ hτ →ₗ[D] N)
    (q : Q) (l : Module.Dual D P) :
    (invariantEquiv D X Y ρ τ hρ hτ N f).val q l =
      f (generator (coeffAction ρ τ) (delta D X Y) (equivariant_delta X Y ρ τ hρ hτ)
        (l ⊗ₜ[D] q)) := rfl

end IsoComm.V23.Koszul
