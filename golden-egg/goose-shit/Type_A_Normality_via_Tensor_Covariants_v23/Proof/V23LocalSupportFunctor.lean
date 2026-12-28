import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The sheaf of sections with closed support

For an open `V` of a scheme `X`, take the kernel of the adjunction unit for
the inclusion `j : V ⟶ X`. This is the sheaf on `X` inside the inverse image in
Definition 4.4. One gets the same stalks on the closed complement.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X : Scheme.{0}} (V : X.Opens) {F G : X.Modules}

/-- Restriction to the open complement, viewed as a map to the direct image. -/
abbrev toOpen (F : X.Modules) : F ⟶ (pushforward V.ι).obj (F.restrict V.ι) :=
  (restrictAdjunction V.ι).unit.app F

/-- The kernel sheaf of Definition 4.4, before applying inverse image. -/
def supported : X.Modules ⥤ X.Modules where
  obj F := kernel (toOpen V F)
  map {F G} f := kernel.map (toOpen V F) (toOpen V G) f
    ((restrictFunctor V.ι ⋙ pushforward V.ι).map f)
    ((restrictAdjunction V.ι).unit.naturality f).symm
  map_id F := kernel.map_id _ _ _
  map_comp f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]

abbrev incl (F : X.Modules) : (supported V).obj F ⟶ F := kernel.ι (toOpen V F)

instance incl_mono (F : X.Modules) : Mono (incl V F) :=
  inferInstanceAs (Mono (kernel.ι (toOpen V F)))

@[reassoc (attr := simp)]
theorem supported_natural (f : F ⟶ G) :
    (supported V).map f ≫ incl V G = incl V F ≫ f :=
  kernel.lift_ι _ _ _

instance supported_additive : (supported V).Additive where
  map_add := by
    intro F G f g
    rw [← cancel_mono (incl V G), Preadditive.add_comp, supported_natural,
      supported_natural, supported_natural, Preadditive.comp_add]

theorem toOpen_zero (F : X.Modules) (U : X.Opens) (x : Γ(F, U)) :
    (toOpen V F).app U x = 0 ↔
      F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x = 0 := by
  rw [toOpen, restrictAdjunction_unit_app_app]
  have e : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  have aux (W : X.Opens) (h : W ≤ U) (he : W = U ⊓ V) :
      F.presheaf.map (homOfLE h).op x = 0 ↔
      F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x = 0 := by
    subst W
    rfl
  exact aux _ _ e

theorem supported_sections (F : X.Modules) (U : X.Opens) (x : Γ(F, U)) :
    F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x = 0 ↔
      ∃ y : Γ((supported V).obj F, U), (incl V F).app U y = x := by
  rw [← toOpen_zero]
  let D : X.Modules ⥤ ModuleCat Γ(X, U) :=
    SheafOfModules.evaluation X.ringCatSheaf (.op U)
  have : PreservesFiniteLimits D :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (.op U)
  have h := ShortComplex.exact_kernel (toOpen V F)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (h.map_of_mono_of_preservesKernel D
      (inferInstanceAs (Mono (kernel.ι (toOpen V F)))) inferInstance) x

end IsoComm.V23.Support
