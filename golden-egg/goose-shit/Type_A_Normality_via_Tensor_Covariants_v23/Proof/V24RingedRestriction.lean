import Proof.V24RingedSupport

/-!
# Underlying abelian sheaf of the module restriction

For an open immersion, the inverse image of abelian sheaves is naturally
the usual restriction. The resulting comparison for restricted
cohomology is natural in the original derived object.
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
variable {X Y W : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (i : W ⟶ Y)

def restrictForget :
    restrictFunctor j ⋙ Upper.underlying Y ≅ Upper.restrictAb X j.base :=
  Functor.isoWhiskerLeft (Upper.underlying X)
    (j.isOpenEmbedding.sheafPullbackIso AddCommGrpCat).symm

/-- Apply the open restriction on the derived category, take its cohomology
in degree a, and pull the resulting module back along i. -/
abbrev restrictedH (a : ℤ) : DerivedCategory X.Modules ⥤ Modules i :=
  (restrictFunctor j).mapDerivedCategory ⋙ homologyFunctor _ a ⋙ pull i

def restrictedForget (a : ℤ) :
    restrictedH j i a ⋙ SheafOfModules.toSheaf (ring i) ≅
      Upper.restrictedH X j.base i.base a :=
  Functor.isoWhiskerRight (Affine.derivedH (restrictFunctor j) a)
    (Upper.underlying Y ⋙ Upper.inverse i.base) ≪≫
  Functor.isoWhiskerLeft (homologyFunctor _ a)
    (Functor.isoWhiskerRight (restrictForget j) (Upper.inverse i.base)) ≪≫
  (Upper.restrictIso X j.base i.base a).symm

theorem restriction_zero_iff (K : DerivedCategory X.Modules) (a : ℤ) :
    IsZero ((restrictedH j i a).obj K) ↔
      IsZero ((Upper.restrictedH X j.base i.base a).obj K) := by
  rw [underlying_zero_iff]
  exact ⟨fun h => h.of_iso ((restrictedForget j i a).app K).symm,
    fun h => h.of_iso ((restrictedForget j i a).app K)⟩

end IsoComm.V23.Ringed
