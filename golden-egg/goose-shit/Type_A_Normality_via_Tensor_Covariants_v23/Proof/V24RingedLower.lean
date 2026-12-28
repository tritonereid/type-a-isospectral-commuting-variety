import Proof.V24RingedSupport
import Proof.V24StratumSupport

/-!
# Lemma 4.8 as a statement of modules over the inverse image ring

First restrict to the ambient open layer, then apply the right derived
closed-support functor of Definition 4.4. The resulting module sheaf
vanishes below the rank bound.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open V19 V19.Hilb V19.Hilb.Glued V19.Cx V19.Cech.Balance

variable {X Y W : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
  (i : W ⟶ Y) [IsClosedImmersion i]

/-- Restrict to the open layer before applying closed support. -/
abbrev onPart (a : ℤ) : DerivedCategory.Plus X.Modules ⥤ Modules i :=
  (restrictFunctor j).rightDerivedFunctorPlus ⋙ localCohomology i a

def onPartForget (V : X.Opens) (h : complement i = j ⁻¹ᵁ V)
    (Z : DerivedCategory.Plus X.Modules) (a : ℤ) :
    under ((onPart j i a).obj Z) ≅ Support.onPart j i V Z a := by
  have e := additiveComparison i ((restrictFunctor j).rightDerivedFunctorPlus.obj Z) a
  rw [h] at e
  exact e

theorem onPart_zero_iff (V : X.Opens) (h : complement i = j ⁻¹ᵁ V)
    (Z : DerivedCategory.Plus X.Modules) (a : ℤ) :
    IsZero ((onPart j i a).obj Z) ↔ IsZero (Support.onPart j i V Z a) := by
  rw [underlying_zero_iff]
  exact ⟨fun k => k.of_iso (onPartForget j i V h Z a).symm,
    fun k => k.of_iso (onPartForget j i V h Z a)⟩

variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev localSheaf (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :
    Modules (Parts.inclusion s) :=
  (onPart (Parts.U n m s.rank).ι (Parts.inclusion s) a).obj Z

lemma stratum_complement :
    complement (Parts.inclusion s) =
      (Parts.U n m s.rank).ι ⁻¹ᵁ Support.apart (R:=Sheaves.ring n m) s.diagonal := by
  apply TopologicalSpace.Opens.ext
  exact (Parts.complement s).symm

def localSheafForget (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :
    under (localSheaf s Z a) ≅ Support.localSheaf s Z a :=
  onPartForget _ _ _ (stratum_complement s) Z a

theorem localSheaf_iff (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :
    IsZero (localSheaf s Z a) ↔ ∀ x : s.locus,
      IsZero (Support.supportedH (R:=Sheaves.ring n m) x.val s.diagonal a Z) :=
  (onPart_zero_iff _ _ _ (stratum_complement s) Z a).trans (Support.localSheaf_iff s Z a)

/-- The lower bound on closed-support cohomology of the geometric direct image. -/
theorem lemma48 (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (a : ℤ) (ha : a < s.rank) :
    IsZero (localSheaf s (Bundles.pushPlus M Finset.univ) a) :=
  (onPart_zero_iff _ _ _ (stratum_complement s) _ _).mpr (Support.lemma48 s M a ha)

end IsoComm.V23.Ringed
