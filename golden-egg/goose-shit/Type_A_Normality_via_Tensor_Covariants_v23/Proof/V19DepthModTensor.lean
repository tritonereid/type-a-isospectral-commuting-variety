import Proof.V19DepthModSquareNatural

/-! # The pullback comparison and its image on pure tensors -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open TensorProduct
variable {a : Spec R ⟶ X} {b : Spec S ⟶ Y} [IsOpenImmersion a] [IsOpenImmersion b]
  {p : Y ⟶ X} [Algebra R S] (w : b ≫ p = affineMap R S ≫ a)
  (M : X.Modules) [M.IsQuasicoherent]

def pullEquiv : (S ⊗[R] Sec a M) ≃ₗ[S] Sec b (P p M) :=
  (tensorEquiv (pullbackPushforwardAdjunction (affineMap R S)) (M.restrict a)).trans
    (moduleSpecΓFunctor.mapIso (restrictPull w M)).toLinearEquiv

theorem pullEquiv_one (x : Sec a M) :
    pullEquiv w M (1 ⊗ₜ[R] x) = (restrictMap w M).app ⊤ x := by
  rw [pullEquiv,LinearEquiv.trans_apply,tensorEquiv_one,restrictMap,
    Adjunction.homEquiv_unit,Hom.comp_app,pushforward_map_app]
  rfl

theorem pullEquiv_tmul (s : S) (x : Sec a M) :
    pullEquiv w M (s ⊗ₜ[R] x) =
      s • (show Sec b (P p M) from (restrictMap w M).app ⊤ x) := by
  rw [← pullEquiv_one,← _root_.map_smul,smul_tmul',smul_eq_mul,mul_one]

def pullTilde :
    tilde (ModuleCat.of S (S ⊗[R] Sec a M)) ≅ (P p M).restrict b :=
  (tilde.functor S).mapIso (explicitIso (Sec a M)).toModuleIso ≪≫
    toPull (pullbackPushforwardAdjunction (affineMap R S)) (M.restrict a) ≪≫
      restrictPull w M

variable {R' S' : CommRingCat.{0}}
    {a' : Spec R' ⟶ X} {b' : Spec S' ⟶ Y}
    [IsOpenImmersion a'] [IsOpenImmersion b'] [Algebra R' S']
    (w' : b' ≫ p = affineMap R' S' ≫ a')
    {g : R ⟶ R'} {j : S ⟶ S'}
    [IsOpenImmersion (Spec.map g)] [IsOpenImmersion (Spec.map j)]
    (h : Spec.map g ≫ a = a') (k : Spec.map j ≫ b = b')

lemma pullEquiv_natural (s : S) (x : Sec a M) :
    openStep (P p M) k (pullEquiv w M (s ⊗ₜ[R] x)) =
      pullEquiv w' M (j s ⊗ₜ[R'] openStep M h x) := by
  rw [pullEquiv_tmul,pullEquiv_tmul,map_smulₛₗ,pull_natural w M w' h k]

end IsoComm.V19.Hilb.Affine
