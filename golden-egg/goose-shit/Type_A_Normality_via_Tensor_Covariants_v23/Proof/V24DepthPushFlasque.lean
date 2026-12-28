import Proof.V23LocalSupportBridge

/-!
# Flasque sheaves for pushforwards and supports

Both ordinary functors carry flasque sheaves to flasque sheaves.
For support, one extends a section and prescribes the zero section on
the complement. Over a Noetherian source, the same resolutions compute
the derived pushforward to an arbitrary scheme.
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

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (V : X.Opens) {M : X.Modules}

theorem push_flasque (h : Flasque M) : Flasque ((pushforward f).obj M) := by
  intro A B i
  exact h ((TopologicalSpace.Opens.map f.base).map i)

theorem support_flasque (h : Flasque M) : Flasque ((supported V).obj M) := by
  intro A B i s
  let W : Unit → X.Opens := fun _ => B ⊓ V
  let a := (incl V M).app A s
  have k := leOfHom i
  have hz : ∀ u (L : X.Opens) (q : L ≤ A), L ≤ W u → raw M q a = 0 := by
    intro u L q he
    have hl : L ≤ A ⊓ V := le_inf q (he.trans inf_le_right)
    rw [← raw_raw M (show A ⊓ V ≤ A from inf_le_left) hl, show a = _ from rfl,
      incl_zero, map_zero]
  obtain ⟨x, hx, hv⟩ := V19.Cech.Direct.extend h k W (fun _ => inf_le_left) a hz
  obtain ⟨b,rfl⟩ := (supported_sections V M B x).mp (hv ())
  refine ⟨b,mono_app (incl V M) _ ?_⟩
  exact (raw_hom (incl V M) k b).symm.trans hx

theorem epi_of_surj {N : Y.Modules} {P : Y.Modules} (u : N ⟶ P)
    (h : ∀ W : Y.Opens, Function.Surjective (u.app W)) : Epi u where
  left_cancellation := by
    intro Q g k e
    apply hom_ext
    intro W
    ext b
    obtain ⟨a,rfl⟩ := h W b
    exact congrArg (fun v : N ⟶ Q => v.app W a) e

variable [NoetherianSpace X]

theorem push_exact (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (ha : Flasque S.X₁) (hb : Flasque S.X₂) : (S.map (pushforward f)).ShortExact := by
  have := hs.mono_f
  refine { exact := hs.exact.map_of_mono_of_preservesKernel _ hs.mono_f inferInstance
           mono_f := inferInstanceAs (Mono ((pushforward f).map S.f))
           epi_g := epi_of_surj _ ?_ }
  intro W
  exact flasque_lift hs ha hb (f ⁻¹ᵁ W)

theorem push_resolutions : Coresolving Flasque (pushforward f) where
  inj I _ := injective_flasque I
  quotient _ := flasque_quotient
  exact := push_exact f

theorem push_unit (K : CochainComplex.Plus X.Modules) (h : ∀ i, Flasque (K.obj.X i)) :
    IsIso ((pushforward f).rightDerivedFunctorPlusUnit.app K) :=
  (push_resolutions f).isIso_unit K h

end IsoComm.V23.DepthPush
