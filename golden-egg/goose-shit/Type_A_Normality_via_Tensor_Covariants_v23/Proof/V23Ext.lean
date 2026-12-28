import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Proof.V23Detection
import Mathlib.Algebra.Category.ModuleCat.Ulift

/-! # Naturality of the shift from a single-term test to mathlib Ext -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (N M : ModuleCat.{0} R) (i : ℕ)

abbrev HomTest := (singleFunctor (ModuleCat.{0} R) i).obj N ⟶
  (singleFunctor (ModuleCat.{0} R) 0).obj M

abbrev shiftSrc :=
  ((singleFunctors (ModuleCat.{0} R)).shiftIso (i : ℤ) 0 i (by simp)).app N

def moved : HomTest N M i ≃ₗ[R] ShiftedHom ((singleFunctor _ 0).obj N)
    ((singleFunctor _ 0).obj M) (i : ℤ) := by
  let F := shiftFunctor (D R) (i : ℤ)
  let E := F.asEquivalence.fullyFaithfulFunctor.homEquiv (X := (singleFunctor _ i).obj N)
    (Y := (singleFunctor _ 0).obj M)
  let e := (shiftSrc N i)
  refine { toEquiv := E.trans (Iso.homCongr e (Iso.refl _))
           map_add' := ?_
           map_smul' := ?_ }
  · intro f g
    change e.inv ≫ F.map (f+g) ≫ 𝟙 _ = (e.inv ≫ F.map f ≫ 𝟙 _) + (e.inv ≫ F.map g ≫ 𝟙 _)
    simp only [Category.comp_id,Functor.map_add,Preadditive.comp_add]
  · intro r f
    change e.inv ≫ F.map (r • f) ≫ 𝟙 _ = r • (e.inv ≫ F.map f ≫ 𝟙 _)
    simp only [Category.comp_id,Functor.map_smul,Linear.comp_smul]

lemma moved_apply (x : HomTest N M i) :
    moved N M i x = (shiftSrc N i).inv ≫ (shiftFunctor (D R) (i : ℤ)).map x := by
  exact congrArg ((shiftSrc N i).inv ≫ ·) (Category.comp_id ((shiftFunctor (D R) (i : ℤ)).map x))

def extTest : HomTest N M i ≃ₗ[R] Ext N M i :=
  (moved N M i).trans Ext.homLinearEquiv.symm

lemma hom_extTest (x : HomTest N M i) :
    (extTest N M i x).hom = moved N M i x :=
  (Ext.homLinearEquiv (R := R) (X := N) (Y := M) (n := i)).apply_symm_apply _

lemma extTest_natural {N' : ModuleCat.{0} R} (f : N' ⟶ N) (x : HomTest N M i) :
    extTest N' M i ((singleFunctor _ i).map f ≫ x) =
      (Ext.mk₀ f).comp (extTest N M i x) (zero_add i) := by
  apply Ext.homEquiv.injective
  change (extTest N' M i _).hom = (Ext.comp _ _ _).hom
  rw [Ext.comp_hom,Ext.mk₀_hom,ShiftedHom.mk₀_comp,hom_extTest,hom_extTest,
    moved_apply,moved_apply,Functor.map_comp,← Category.assoc,← Category.assoc]
  have h := ((singleFunctors (ModuleCat.{0} R)).shiftIso (i : ℤ) 0 i (by simp)).inv.naturality f
  exact congrArg (· ≫ (shiftFunctor (D R) (i : ℤ)).map x) h.symm

end IsoComm.V23.Support
