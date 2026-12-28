import Proof.V23KoszulCoeffChange
import Proof.V23KoszulSpecialization
import Proof.V23KoszulDiagonal

/-! # Specialization of the complex defined by two equivariant algebras -/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 110000

variable {D S : Type} [CommRing D] [CommRing S] [Algebra D S]
  {P Q P' Q' : Type} [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]
  [CommRing P'] [Algebra D P'] [Algebra S P'] [IsScalarTower D S P']
  [CommRing Q'] [Algebra D Q'] [Algebra S Q'] [IsScalarTower D S Q']
  [Module.Finite D P] [Module.Projective D P]
  {f : P →ₐ[D] P'} {g : Q →ₐ[D] Q'}
  (hf : IsBaseChange S f.toLinearMap) (hg : IsBaseChange S g.toLinearMap)
  {G : Type} [Group G]
  {ρ : G →* (P ≃ₐ[D] P)} {τ : G →* (Q ≃ₐ[D] Q)}
  {ρ' : G →* (P' ≃ₐ[S] P')} {τ' : G →* (Q' ≃ₐ[S] Q')}
  (h₁ : ∀ a p, f (ρ a p) = ρ' a (f p)) (h₂ : ∀ a q, g (τ a q) = τ' a (g q))
  {k ι : Type} [CommRing k] [Algebra k P] [Algebra k Q] [Algebra k P'] [Algebra k Q']
  {X : MvPolynomial ι k →ₐ[k] P} {Y : MvPolynomial ι k →ₐ[k] Q}
  {X' : MvPolynomial ι k →ₐ[k] P'} {Y' : MvPolynomial ι k →ₐ[k] Q'}
  (hx : ∀ p, f (X p) = X' p) (hy : ∀ p, g (Y p) = Y' p)
  [MulAction G ι] [Fintype ι] [DecidableEq ι]
  {hρ : ∀ (a : G) (i : ι), ρ a (X (MvPolynomial.X i)) = X (MvPolynomial.X (a • i))}
  {hτ : ∀ (a : G) (i : ι), τ a (Y (MvPolynomial.X i)) = Y (MvPolynomial.X (a • i))}
  {hρ' : ∀ (a : G) (i : ι), ρ' a (X' (MvPolynomial.X i)) = X' (MvPolynomial.X (a • i))}
  {hτ' : ∀ (a : G) (i : ι), τ' a (Y' (MvPolynomial.X i)) = Y' (MvPolynomial.X (a • i))}

def algebraChangeH :
    invariantH D X Y ρ τ hρ hτ →ₗ[D] invariantH S X' Y' ρ' τ' hρ' hτ' :=
  extendHzero (coeffMap hf hg) _ _ (coeffMap_action hf hg ρ τ ρ' τ' h₁ h₂)
    _ _ (coeffMap_delta hf hg X Y X' Y' hx hy) _ _

variable [Fintype G] [Invertible (Fintype.card G : D)] [Invertible (Fintype.card G : S)]

lemma algebraChangeH_base :
    IsBaseChange S (algebraChangeH hf hg h₁ h₂ hx hy
      (hρ := hρ) (hτ := hτ) (hρ' := hρ') (hτ' := hτ')) :=
  extendHzero_base _ _ _ _ _ _ _ _ _ (coeffMap_base hf hg)

lemma algebraChangeH_pure (l : Module.Dual D P) (q : Q) :
    algebraChangeH hf hg h₁ h₂ hx hy (ofPure D X Y ρ τ hρ hτ l q) =
      ofPure S X' Y' ρ' τ' hρ' hτ' (hf.toDual l) (g q) := by
  rw [algebraChangeH,ofPure,extendHzero_generator,coeffMap_tmul]
  rfl

variable {R A E : Type} [CommRing R] [Algebra R D] [Algebra R S] [IsScalarTower R D S]
  [AddCommGroup A] [Module R A] {u : A →ₗ[R] S}
  [Module.Flat R D] [Module.Projective D Q]
  [AddCommGroup E] [Module R E] [Module D E] [IsScalarTower R D E] [Module.Flat R E]

include hf hg h₁ h₂ hx hy in
theorem algebra_specialize_exact (hu : IsBaseChange D u)
    (e : invariantH D X Y ρ τ hρ hτ ≃ₗ[D] E)
    (he : ∀ i, Function.Exact (equivDiff X Y ρ τ hρ hτ (i+1)) (equivDiff X Y ρ τ hρ hτ i))
    (q : ℕ) :
    Function.Exact (equivDiff X' Y' ρ' τ' hρ' hτ' (q+1)) (equivDiff X' Y' ρ' τ' hρ' hτ' q) :=
  specialize_exact (coeffMap hf hg) _ _ (coeffMap_action hf hg ρ τ ρ' τ' h₁ h₂)
    _ _ (coeffMap_delta hf hg X Y X' Y' hx hy) _ _
    (coeffMap_base hf hg) hu e he q

end IsoComm.V23.Koszul
