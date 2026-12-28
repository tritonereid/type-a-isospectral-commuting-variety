import Proof.V23KoszulRetract
import Proof.V23KoszulEquivariant

/-! # Base change of dual tensor coefficients and of their two actions -/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000

variable {D S : Type} [CommRing D] [CommRing S] [Algebra D S]

section Tensor
variable {M N M' N' : Type} [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N]
  [AddCommGroup M'] [Module D M'] [Module S M'] [IsScalarTower D S M']
  [AddCommGroup N'] [Module D N'] [Module S N'] [IsScalarTower D S N']
  {f : M →ₗ[D] M'} {g : N →ₗ[D] N'} (hf : IsBaseChange S f) (hg : IsBaseChange S g)

def tensorBase :
    S ⊗[D] (M ⊗[D] N) ≃ₗ[S] M' ⊗[S] N' :=
  (AlgebraTensorModule.assoc D D S S M N).symm.trans
    ((AlgebraTensorModule.congr hf.equiv (LinearEquiv.refl D N)).trans (hg.tensorEquiv M').symm)

lemma tensorBase_tmul (m : M) (n : N) :
    tensorBase hf hg ((1 : S) ⊗ₜ[D] (m ⊗ₜ[D] n)) = f m ⊗ₜ[S] g n := by
  have h : hg.tensorEquiv M' (f m ⊗ₜ[S] g n) = f m ⊗ₜ[D] n := by
    simp [IsBaseChange.tensorEquiv,IsBaseChange.equiv_symm_apply]
  simp [tensorBase,IsBaseChange.equiv_tmul,← h]

end Tensor

section Restrict
variable (R D : Type) [CommRing R] [CommRing D] [Algebra R D] (P Q : Type)
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]

scoped instance (priority := low) coeffRestrict : Module R (Coeff D P Q) :=
  Module.compHom _ (algebraMap R D)

scoped instance (priority := low) coeffTower : IsScalarTower R D (Coeff D P Q) :=
  IsScalarTower.of_compHom _ _ _

end Restrict

variable {P Q P' Q' : Type} [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]
  [CommRing P'] [Algebra D P'] [Algebra S P'] [IsScalarTower D S P']
  [CommRing Q'] [Algebra D Q'] [Algebra S Q'] [IsScalarTower D S Q']
  [Module.Finite D P] [Module.Projective D P]
  {f : P →ₐ[D] P'} {g : Q →ₐ[D] Q'}
  (hf : IsBaseChange S f.toLinearMap) (hg : IsBaseChange S g.toLinearMap)

def coeffBase : S ⊗[D] Coeff D P Q ≃ₗ[S] Coeff S P' Q' :=
  tensorBase (baseChange_dual hf) hg

def coeffMap : Coeff D P Q →ₗ[D] Coeff S P' Q' :=
  ((coeffBase hf hg).restrictScalars D).toLinearMap.comp (TensorProduct.mk D S _ 1)

lemma coeffMap_base : IsBaseChange S (coeffMap hf hg) :=
  IsBaseChange.of_equiv (coeffBase hf hg) fun _ => rfl

lemma coeffMap_tmul (l : Module.Dual D P) (q : Q) :
    coeffMap hf hg (l ⊗ₜ[D] q) = hf.toDual l ⊗ₜ[S] g q :=
  tensorBase_tmul (baseChange_dual hf) hg l q

lemma coeffMap_left (p : P) (m : Coeff D P Q) :
    coeffMap hf hg (left D P Q p m) = left S P' Q' (f p) (coeffMap hf hg m) := by
  suffices h : (coeffMap hf hg).comp (left D P Q p) =
      ((left S P' Q' (f p)).restrictScalars D).comp (coeffMap hf hg) from DFunLike.congr_fun h m
  refine coeff_ext D P Q ?_
  intro l q
  have h : hf.toDual (l.comp (Algebra.lmul D P p)) =
      (hf.toDual l).comp (Algebra.lmul S P' (f p)) := by
    apply hf.algHom_ext
    intro x
    change _ = hf.toDual l (f p * f x)
    rw [← map_mul f]
    exact (hf.toDual_comp_apply (l.comp (Algebra.lmul D P p)) x).trans
      (hf.toDual_comp_apply l (p*x)).symm
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    left_tmul,coeffMap_tmul,coeffMap_tmul,left_tmul,h]

lemma coeffMap_right (q : Q) (m : Coeff D P Q) :
    coeffMap hf hg (right D P Q q m) = right S P' Q' (g q) (coeffMap hf hg m) := by
  suffices h : (coeffMap hf hg).comp (right D P Q q) =
      ((right S P' Q' (g q)).restrictScalars D).comp (coeffMap hf hg) from DFunLike.congr_fun h m
  refine coeff_ext D P Q ?_
  intro l x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    right_tmul,coeffMap_tmul,coeffMap_tmul,right_tmul,map_mul g]

variable {G : Type} [Group G]
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q))
  (ρ' : G →* (P' ≃ₐ[S] P')) (τ' : G →* (Q' ≃ₐ[S] Q'))

lemma coeffMap_action
    (hρ : ∀ a p, f (ρ a p) = ρ' a (f p)) (hτ : ∀ a q, g (τ a q) = τ' a (g q))
    (a : G) (m : Coeff D P Q) :
    coeffMap hf hg (coeffAction ρ τ a m) = coeffAction ρ' τ' a (coeffMap hf hg m) := by
  suffices h : (coeffMap hf hg).comp (coeffAction ρ τ a) =
      ((coeffAction ρ' τ' a).restrictScalars D).comp (coeffMap hf hg) from DFunLike.congr_fun h m
  refine coeff_ext D P Q ?_
  intro l q
  have h : hf.toDual (l.comp (ρ a⁻¹).toLinearMap) =
      (hf.toDual l).comp (ρ' a⁻¹).toLinearMap := by
    apply hf.algHom_ext
    intro p
    change _ = hf.toDual l (ρ' a⁻¹ (f p))
    rw [← hρ]
    exact (hf.toDual_comp_apply (l.comp (ρ a⁻¹).toLinearMap) p).trans
      (hf.toDual_comp_apply l (ρ a⁻¹ p)).symm
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    coeffAction_tmul,coeffMap_tmul,coeffMap_tmul,coeffAction_tmul,h,hτ]

variable {k ι : Type} [CommRing k] [Algebra k P] [Algebra k Q] [Algebra k P'] [Algebra k Q']
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (X' : MvPolynomial ι k →ₐ[k] P') (Y' : MvPolynomial ι k →ₐ[k] Q')

lemma coeffMap_delta (hx : ∀ p, f (X p) = X' p) (hy : ∀ p, g (Y p) = Y' p)
    (i : ι) (m : Coeff D P Q) :
    coeffMap hf hg (delta D X Y i m) = delta S X' Y' i (coeffMap hf hg m) := by
  rw [delta,delta,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,
    coeffMap_left,coeffMap_right,hx,hy]

end IsoComm.V23.Koszul
