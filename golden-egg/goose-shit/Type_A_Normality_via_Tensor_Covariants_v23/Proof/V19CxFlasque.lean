import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Restrictions of injective module sheaves are surjective. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

open PresheafOfModules

private theorem free_mono {C : Type} [SmallCategory C] {R : Cᵒᵖ ⥤ RingCat.{0}}
    {U V : C} (e : U ⟶ V) [Mono e] : Mono ((free R).map (yoneda.map e)) := by
  apply PresheafOfModules.mono_of_injective
  intro W
  exact Finsupp.mapDomain_injective (f := fun x : W.unop ⟶ U => x ≫ e)
    (M := R.obj W) fun _ _ h => (cancel_mono e).mp h

private theorem surj {C : Type} [SmallCategory C] {R : Cᵒᵖ ⥤ RingCat.{0}}
    (I : PresheafOfModules.{0} R) [Injective I]
    {U V : C} (e : U ⟶ V) [Mono e] :
    Function.Surjective (I.presheaf.map e.op) := by
  intro x
  let g := (freeYonedaEquiv (M := I) (X := U)).symm x
  let := free_mono (R := R) e
  obtain ⟨h, hh⟩ := Injective.factors g ((free R).map (yoneda.map e))
  refine ⟨freeYonedaEquiv h, ?_⟩
  change (ConcreteCategory.hom (((toPresheaf R ⋙
    (Functor.whiskeringRight Cᵒᵖ Ab (Type 0)).obj (forget Ab)).obj I).map e.op))
      (yonedaEquiv ((freeAdjunction R).homEquiv _ _ h)) = _
  rw [yonedaEquiv_naturality, ← Adjunction.homEquiv_naturality_left, hh]
  exact freeYonedaEquiv.apply_symm_apply x

/-- Each section on the smaller open extends to the larger open. -/
def Flasque (I : X.Modules) : Prop :=
  ∀ ⦃U V : X.Opens⦄ (e : U ⟶ V), Function.Surjective (I.presheaf.map e.op)

/-- An injective sheaf of modules is flasque. -/
theorem injective_flasque (I : X.Modules) [hI : Injective I] : Flasque I := by
  let : Injective I.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).map_injective I hI
  intro U V e
  exact surj I.val e

end IsoComm.V19.Cech.Direct

