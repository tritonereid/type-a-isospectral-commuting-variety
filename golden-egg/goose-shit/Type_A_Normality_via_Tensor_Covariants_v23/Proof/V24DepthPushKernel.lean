import Proof.V23LocalSupportBridge

/-!
# Ordinary pushforward commutes with sections with closed support

Over any open of the target the defining vanishing condition agrees
with the vanishing condition over its inverse image. We construct the
canonical map to the kernel and prove bijectivity on all opens.
-/

noncomputable section
namespace IsoComm.V23.DepthPush
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry Scheme.Modules TopologicalSpace
open V19.Cech.Direct Support
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens) (M : X.Modules)

def pushKernel :
    (pushforward f).obj ((supported (f ⁻¹ᵁ V)).obj M) ⟶
      (supported V).obj ((pushforward f).obj M) :=
  kernel.lift _ ((pushforward f).map (incl (f ⁻¹ᵁ V) M)) (by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply (toOpen_zero V ((pushforward f).obj M) U _).mpr
    exact incl_zero (f ⁻¹ᵁ V) M (f ⁻¹ᵁ U) x)

lemma pushKernel_incl :
    pushKernel f V M ≫ incl V ((pushforward f).obj M) =
      (pushforward f).map (incl (f ⁻¹ᵁ V) M) :=
  kernel.lift_ι _ _ _

lemma pushKernel_apply (U : Y.Opens) (x : Γ((supported (f ⁻¹ᵁ V)).obj M, f ⁻¹ᵁ U)) :
    (incl V ((pushforward f).obj M)).app U ((pushKernel f V M).app U x) =
      (incl (f ⁻¹ᵁ V) M).app (f ⁻¹ᵁ U) x :=
  congrArg (fun g => Scheme.Modules.Hom.app g U x) (pushKernel_incl f V M)

instance kernel_iso : IsIso (pushKernel f V M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    apply mono_app (incl (f ⁻¹ᵁ V) M) (f ⁻¹ᵁ U)
    exact (pushKernel_apply f V M U x).symm.trans
      ((congrArg (fun z => (incl V ((pushforward f).obj M)).app U z) h).trans
        (pushKernel_apply f V M U y))
  · intro x
    let y : Γ(M, f ⁻¹ᵁ U) := (incl V ((pushforward f).obj M)).app U x
    obtain ⟨z,hz⟩ := (supported_sections (f ⁻¹ᵁ V) M (f ⁻¹ᵁ U) y).mp
      (incl_zero V ((pushforward f).obj M) U x)
    exact ⟨z,mono_app (incl V ((pushforward f).obj M)) U
      ((pushKernel_apply f V M U z).trans hz)⟩

def pushSupport :
    supported (f ⁻¹ᵁ V) ⋙ pushforward f ≅ pushforward f ⋙ supported V :=
  NatIso.ofComponents (fun M => asIso (pushKernel f V M)) (by
    intro A B g
    apply (cancel_mono (incl V ((pushforward f).obj B))).mp
    dsimp only [Functor.comp_map,asIso_hom]
    rw [Category.assoc, pushKernel_incl, ← Functor.map_comp, supported_natural,
      Category.assoc, supported_natural, ← Category.assoc, pushKernel_incl, Functor.map_comp])

end IsoComm.V23.DepthPush
