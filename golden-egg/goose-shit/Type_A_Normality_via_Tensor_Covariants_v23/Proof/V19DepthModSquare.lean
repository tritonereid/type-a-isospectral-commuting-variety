import Proof.V19DepthModOpen

/-! # Compatibility of inverse image with the restriction adjunction -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

variable {a : Spec R ⟶ X} {b : Spec S ⟶ Y} [IsOpenImmersion a] [IsOpenImmersion b]
  {p : Y ⟶ X} {f : Spec S ⟶ Spec R} (w : b ≫ p = f ≫ a)
  (M : X.Modules)


def squareIso :
    pushforward b ⋙ pushforward p ≅ pushforward f ⋙ pushforward a :=
  pushforwardComp _ _ ≪≫ pushforwardCongr w ≪≫ (pushforwardComp _ _).symm

def restrictPullAdj :
    Scheme.Modules.pullback p ⋙ restrictFunctor b ⊣ pushforward f ⋙ pushforward a :=
  ((pullbackPushforwardAdjunction p).comp (restrictAdjunction b)).ofNatIsoRight
    (squareIso w)

def restrictPull :
    (Scheme.Modules.pullback f).obj (M.restrict a) ≅
      ((Scheme.Modules.pullback p).obj M).restrict b :=
  (((restrictAdjunction a).comp (pullbackPushforwardAdjunction f)).leftAdjointUniq
    (restrictPullAdj w)).app M

def restrictMap :
    M.restrict a ⟶ (pushforward f).obj (((Scheme.Modules.pullback p).obj M).restrict b) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _ (restrictPull w M).hom

theorem restrictMap_eq :
    restrictMap w M =
      ((restrictAdjunction a).homEquiv _ _).symm
        (((pullbackPushforwardAdjunction p).comp (restrictAdjunction b)).unit.app M ≫
          (squareIso w).hom.app _) := by
  apply (restrictAdjunction a).homEquiv _ _ |>.injective
  erw [Equiv.apply_symm_apply]
  change (((restrictAdjunction a).comp (pullbackPushforwardAdjunction f)).homEquiv _ _)
    (restrictPull w M).hom = _
  change _ = (restrictPullAdj w).unit.app M
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _

include w in
lemma square_sub : b ''ᵁ ⊤ ≤ p ⁻¹ᵁ (a ''ᵁ ⊤) := by
  rintro _ ⟨y,_,rfl⟩
  exact ⟨f y,trivial,congrArg (fun u : Spec S ⟶ X => u y) w.symm⟩

end IsoComm.V19.Hilb.Affine
