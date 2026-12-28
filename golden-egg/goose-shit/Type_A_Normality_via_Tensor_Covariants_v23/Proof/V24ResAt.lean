import Proof.V24ResDerived
import Proof.V24UpperInverse
import Proof.V24HyperSheaf

/-! # Restricting a support computation to its locally closed stratum

First restrict the complex to the open subscheme. Derive the kernel of
restriction to the open complement there. Finally take the inverse image
of its cohomology sheaf along the closed immersion. Vanishing can be tested
on the underlying sheaf of abelian groups.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct TopologicalSpace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 105000

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {X Y W : Scheme.{0}} (i : Y ⟶ X) [IsOpenImmersion i] (j : W ⟶ Y)
  (V : X.Opens) (Z : DerivedCategory.Plus X.Modules) (a : ℤ)

abbrev underlying (F : Y.Modules) : Upper.AbSheaf Y.toTopCat :=
  (SheafOfModules.toSheaf.{0} Y.ringCatSheaf).obj F

abbrev onPart :=
  (Upper.inverse j.base).obj (underlying (supportedSheaf (i ⁻¹ᵁ V)
    ((restrictFunctor i).rightDerivedFunctorPlus.obj Z) a))

def partStalk (z : W) :
    (Upper.stalk (X:=W.toTopCat) z).obj (onPart i j V Z a) ≅
      (supportedSheaf V Z a).presheaf.stalk (i (j z)) :=
  let e := (restriction i V Z a).some
  ((Upper.stalkInverse j.base z).app _).symm ≪≫
    (Upper.stalk (X:=Y.toTopCat) (j z)).mapIso
      ((SheafOfModules.toSheaf.{0} Y.ringCatSheaf).mapIso e.symm) ≪≫
        (restrictStalkNatIso i (j z)).app _

theorem part_zero_iff :
    IsZero (onPart i j V Z a) ↔ ∀ z : W,
      Subsingleton ↥((supportedSheaf V Z a).presheaf.stalk (i (j z))) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  apply forall_congr'
  intro z
  rw [← AddCommGrpCat.isZero_iff_subsingleton]
  exact ⟨fun h => h.of_iso (partStalk i j V Z a z).symm,
    fun h => h.of_iso (partStalk i j V Z a z)⟩

theorem part_zero_affine {R : CommRingCat.{0}} (i : Y ⟶ Spec R) [IsOpenImmersion i]
    (J : Ideal R) (Z : DerivedCategory.Plus (Spec R).Modules)
    (h : ∀ z : W, IsZero (supportedH (R:=R) (i (j z)) J a Z)) :
    IsZero (onPart i j (apart J) Z a) :=
  (part_zero_iff _ _ _ _ _).mpr fun z => ModuleCat.isZero_iff_subsingleton.mp (h z)

end IsoComm.V23.Support
