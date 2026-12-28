import Proof.V24ForwardTest

/-! # An equivariant morphism into a module with a critical injection -/

noncomputable section
namespace IsoComm.V23.Forward
open V19 V19.Cx V19.Hilb V19.Hilb.Compare V19.Hilb.External V19.Hyper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 95000
variable {n m : ℕ}

open Sheaves

variable {p : PrimeSpectrum (R n m)} {d : ℕ}
  {A B : ModuleCat.{0} (localRing p)}
  {ρ : Orderings m → (A ⟶ A)} {β : R n m → (A ⟶ A)}
  {π : Orderings m → (B ⟶ B)} {γ : R n m → (B ⟶ B)}

theorem zero_after (ha : (PrimeStratum p.asIdeal).rank = d)
    (u : A ⟶ B) (v : B →ₗ[localRing p] atTerm p d) (hv : Function.Injective v)
    (hs : ∀ σ x, v (π σ x) = sGerm p d σ (v x))
    (hq : ∀ q x, v (γ q x) = qGerm p d q (v x))
    (hS : ∀ σ, ρ σ ≫ u = u ≫ π σ)
    (hQ : ∀ q, β q ≫ u = u ≫ γ q)
    (hz : (∑ σ, ρ σ) = 0) : u = 0 := by
  let b : B ⟶ termAt p d := ModuleCat.ofHom v
  have : Mono b := (ModuleCat.mono_iff_injective b).mpr hv
  rw [← cancel_mono b,zero_comp]
  apply vanish p d ha (u ≫ b) _ _ hz
  · intro σ
    have h : π σ ≫ b = b ≫ permAt p d σ := ModuleCat.hom_ext (LinearMap.ext (hs σ))
    rw [← Category.assoc,hS,Category.assoc,h,Category.assoc]
  · intro q
    have h : γ q ≫ b = b ≫ polyAt p d q := ModuleCat.hom_ext (LinearMap.ext (hq q))
    refine ⟨β q,?_⟩
    rw [← Category.assoc,hQ,Category.assoc,h,Category.assoc]

end IsoComm.V23.Forward
