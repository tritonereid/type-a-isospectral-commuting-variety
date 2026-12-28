import Proof.V23LocalSupportExact

/-! # Restriction to an open subscheme commutes with the sheaf of supported sections -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct TopologicalSpace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 105000
variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsOpenImmersion i] (V : X.Opens) (F : X.Modules)

lemma zero_restrict (U : Y.Opens) (x : Γ(F.restrict i,U)) :
    (toOpen (i ⁻¹ᵁ V) (F.restrict i)).app U x = 0 ↔
      (toOpen V F).app (i ''ᵁ U) x = 0 := by
  rw [toOpen_zero, toOpen_zero]
  have e : i ''ᵁ (U ⊓ i ⁻¹ᵁ V) = i ''ᵁ U ⊓ V := by
    ext z
    change z ∈ Set.image i ((U : Set Y) ∩ i ⁻¹' (V : Set X)) ↔
      z ∈ Set.image i (U : Set Y) ∩ (V : Set X)
    rw [Set.image_inter_preimage]
  have aux (W : X.Opens) (h : W ≤ i ''ᵁ U) (he : W = i ''ᵁ U ⊓ V) :
      F.presheaf.map (homOfLE h).op x = 0 ↔
      F.presheaf.map (homOfLE (show i ''ᵁ U ⊓ V ≤ i ''ᵁ U from inf_le_left)).op x = 0 := by
    subst W
    rfl
  exact aux _ (i.image_mono inf_le_left) e

def restrictKernel :
    (restrictFunctor i).obj ((supported V).obj F) ⟶
      (supported (i ⁻¹ᵁ V)).obj ((restrictFunctor i).obj F) :=
  kernel.lift _ ((restrictFunctor i).map (incl V F)) (by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply (zero_restrict i V F U _).mpr
    exact (toOpen_zero V F _ _).mpr (incl_zero V F _ x))

lemma restrictKernel_incl :
    restrictKernel i V F ≫ incl (i ⁻¹ᵁ V) (F.restrict i) = (restrictFunctor i).map (incl V F) :=
  kernel.lift_ι _ _ _

lemma restrictKernel_apply (U : Y.Opens) (x : Γ(((supported V).obj F).restrict i, U)) :
    (incl (i ⁻¹ᵁ V) (F.restrict i)).app U ((restrictKernel i V F).app U x) =
      (incl V F).app (i ''ᵁ U) x :=
  congrArg (fun g => Scheme.Modules.Hom.app g U x) (restrictKernel_incl i V F)

instance restrictKernel_iso : IsIso (restrictKernel i V F) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    apply mono_app (incl V F) (i ''ᵁ U)
    exact (restrictKernel_apply i V F U x).symm.trans
      ((congrArg (fun z => (incl (i ⁻¹ᵁ V) (F.restrict i)).app U z) h).trans
        (restrictKernel_apply i V F U y))
  · intro x
    let y := (incl (i ⁻¹ᵁ V) (F.restrict i)).app U x
    have hy := (zero_restrict i V F U y).mp
      ((toOpen_zero _ _ _ _).mpr (incl_zero _ _ _ x))
    obtain ⟨z,hz⟩ := (supported_sections V F (i ''ᵁ U) y).mp ((toOpen_zero _ _ _ _).mp hy)
    exact ⟨z,mono_app (incl (i ⁻¹ᵁ V) (F.restrict i)) U
      ((restrictKernel_apply i V F U z).trans hz)⟩

def restrictSupport :
    supported V ⋙ restrictFunctor i ≅ restrictFunctor i ⋙ supported (i ⁻¹ᵁ V) :=
  NatIso.ofComponents (fun F => asIso (restrictKernel i V F)) (by
    intro A B f
    apply (cancel_mono (incl (i ⁻¹ᵁ V) (B.restrict i))).mp
    dsimp only [Functor.comp_map,asIso_hom]
    rw [Category.assoc, restrictKernel_incl, ← Functor.map_comp, supported_natural,
      Category.assoc, supported_natural, ← Category.assoc, restrictKernel_incl, Functor.map_comp])

end IsoComm.V23.Support
