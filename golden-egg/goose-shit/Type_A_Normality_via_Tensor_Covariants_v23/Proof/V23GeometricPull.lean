import Proof.V23GeometricMap
import Proof.V19DepthModTensor

/-! # Functoriality of affine pullback in the module argument -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R S : CommRingCat.{0}} {X Y : Scheme.{0}}
    {a : Spec R ⟶ X} {b : Spec S ⟶ Y} [IsOpenImmersion a] [IsOpenImmersion b]
    {p : Y ⟶ X} {M N : X.Modules} (f : M ⟶ N)

abbrev sectionsMap (a : Spec R ⟶ X) [IsOpenImmersion a] :
    Sec a M →ₗ[R] Sec a N :=
  (moduleSpecΓFunctor.map ((restrictFunctor a).map f)).hom

lemma unit_app_natural (p : Y ⟶ X) (V : X.Opens) :
    ((pullbackPushforwardAdjunction p).unit.app M).app V ≫
      ((Scheme.Modules.pullback p).map f).app (p ⁻¹ᵁ V) =
      f.app V ≫ ((pullbackPushforwardAdjunction p).unit.app N).app V := by
  exact congrArg (fun u : M ⟶ (pushforward p).obj (P p N) => u.app V)
    ((pullbackPushforwardAdjunction p).unit.naturality f).symm

lemma restrictMap_natural {g : Spec S ⟶ Spec R} (w : b ≫ p = g ≫ a)
    (x : Sec a M) :
    sectionsMap ((Scheme.Modules.pullback p).map f) b ((restrictMap w M).app ⊤ x) =
      (restrictMap w N).app ⊤ (sectionsMap f a x) := by
  change ((Scheme.Modules.pullback p).map f).app (b ''ᵁ ⊤) ((restrictMap w M).app ⊤ x) =
    (restrictMap w N).app ⊤ (f.app (a ''ᵁ ⊤) x)
  rw [restrictMap_app,restrictMap_app]
  exact (Descent.Cartesian.app_along ((Scheme.Modules.pullback p).map f) (square_sub w)
    (((pullbackPushforwardAdjunction p).unit.app M).app (a ''ᵁ ⊤) x)).trans
    (congrArg (along (P p N) (square_sub w)) (congrArg
      (fun u : Γ(M,a ''ᵁ ⊤) ⟶ Γ(P p N,p ⁻¹ᵁ (a ''ᵁ ⊤)) => u x)
      (unit_app_natural f p (a ''ᵁ ⊤))))

variable [Algebra R S] (w : b ≫ p = affineMap R S ≫ a)
    [M.IsQuasicoherent] [N.IsQuasicoherent]

lemma pullEquiv_map (s : S) (x : Sec a M) :
    sectionsMap ((Scheme.Modules.pullback p).map f) b
      (pullEquiv w M (s ⊗ₜ[R] x)) =
    pullEquiv w N (s ⊗ₜ[R] sectionsMap f a x) := by
  rw [pullEquiv_tmul,pullEquiv_tmul,_root_.map_smul]
  exact congrArg (s • ·) (restrictMap_natural f w x)

end IsoComm.V19.Hilb.Affine
