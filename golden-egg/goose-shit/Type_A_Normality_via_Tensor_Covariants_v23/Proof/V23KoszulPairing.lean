import Proof.V23KoszulCompatible
import Proof.V23KoszulRelations

/-! # Equivariance and balancing of the canonical pairing -/

noncomputable section
namespace IsoComm.V23.Koszul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000

variable (D : Type) [CommRing D] {P Q k G ι : Type}
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]
  [CommRing k] [Algebra k P] [Algebra k Q] [Group G]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q))
  [MulAction G ι]
  (hρ : ∀ (g : G) (i : ι), ρ g (X (MvPolynomial.X i)) = X (MvPolynomial.X (g • i)))
  (hτ : ∀ (g : G) (i : ι), τ g (Y (MvPolynomial.X i)) = Y (MvPolynomial.X (g • i)))
  (hY : Submodule.span D (Set.range Y) = ⊤)

lemma pair_polynomial (p : MvPolynomial ι k) (q : Q) (l : Module.Dual D P) :
    descended D X Y hY (Y p * q) l =
      descended D X Y hY q (l.comp (Algebra.lmul D P (X p))) := by
  let F := descended D X Y hY
  suffices h : (F.flip l).comp (Algebra.lmul D Q (Y p)) =
      F.flip (l.comp (Algebra.lmul D P (X p))) from DFunLike.congr_fun h q
  apply on_generators D Y hY
  intro r
  change descended D X Y hY (Y p * Y r) l =
    descended D X Y hY (Y r) (l.comp (Algebra.lmul D P (X p)))
  rw [← map_mul,descended_apply,descended_apply,map_mul X]
  rfl

variable [Algebra k D] [IsScalarTower k D P] [IsScalarTower k D Q]

include hρ hτ in
lemma same_permutation (g : G) (p : MvPolynomial ι k) :
    ∃ r, ρ g (X p) = X r ∧ τ g (Y p) = Y r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C a,?_⟩
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply k D P,IsScalarTower.algebraMap_apply k D Q,
      AlgEquiv.commutes,AlgEquiv.commutes]
    exact ⟨rfl,rfl⟩
  | add p q hp hq =>
    obtain ⟨p',hp,hp'⟩ := hp
    obtain ⟨q',hq,hq'⟩ := hq
    exact ⟨p'+q',by simp only [map_add,hp,hp',hq,hq',and_self]⟩
  | mul_X p i hp =>
    obtain ⟨p',hp,hp'⟩ := hp
    exact ⟨p' * MvPolynomial.X (g • i),by simp only [map_mul,hp,hp',hρ,hτ,and_self]⟩

include hρ hτ in
lemma pair_equivariant (g : G) (q : Q) (l : Module.Dual D P) :
    descended D X Y hY (τ g q) l =
      descended D X Y hY q (l.comp (ρ g).toLinearMap) := by
  let F := descended D X Y hY
  suffices h : (F.flip l).comp (τ g).toLinearMap =
      F.flip (l.comp (ρ g).toLinearMap) from DFunLike.congr_fun h q
  apply on_generators D Y hY
  intro p
  change descended D X Y hY (τ g (Y p)) l =
    descended D X Y hY (Y p) (l.comp (ρ g).toLinearMap)
  obtain ⟨r,hr,hr'⟩ := same_permutation D X Y ρ τ hρ hτ g p
  rw [hr',descended_apply,descended_apply,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,hr]

def universalPairing : Compatible D X Y ρ τ (D ⧸ relationIdeal D X Y) :=
  ⟨descended D X Y hY,(mem_compatible D X Y ρ τ _).mpr
    ⟨fun i => pair_polynomial D X Y hY (MvPolynomial.X i),pair_equivariant D X Y ρ τ hρ hτ hY⟩⟩

end IsoComm.V23.Koszul
