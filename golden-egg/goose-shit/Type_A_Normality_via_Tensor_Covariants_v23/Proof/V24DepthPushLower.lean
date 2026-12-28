import Proof.V24RingedDerived

/-!
# Right derived functors preserve lower bounds

A bounded-below object with cohomology in degrees at least r has an
injective representative with zero terms in smaller degrees. Applying
any additive functor to this representative proves the corresponding
cohomology vanishing for its right derived functor.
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
open Ringed

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

def Lower (Z : DerivedCategory.Plus C) (r : ℤ) : Prop :=
  ∀ a : ℤ, a < r → IsZero ((cohomology C a).obj Z)

variable {Z L : DerivedCategory.Plus C} {r : ℤ}

lemma Lower.of_iso (h : Lower Z r) (e : L ≅ Z) : Lower L r :=
  fun a ha => (h a ha).of_iso ((cohomology C a).mapIso e)

theorem Lower.derived [EnoughInjectives C] (h : Lower Z r) (F : C ⥤ D) [F.Additive] :
    Lower (F.rightDerivedFunctorPlus.obj Z) r := by
  have : Z.IsGE r := (DerivedCategory.Plus.isGE_ι_obj_iff Z r).mp
    ((isGE_iff _ _).mpr h)
  obtain ⟨I,hi,⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Z r
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have : K.obj.IsStrictlyGE r :=
    (I.obj.isStrictlyGE_mapHomologicalComplex_obj_iff (InjectiveObject.ι _) r).mpr hi
  let P : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  have : P.IsStrictlyGE r := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i h
    exact F.map_isZero (K.obj.isZero_of_isStrictlyGE r i h)
  let u : Q.obj P ≅ DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj Z) :=
    DerivedCategory.Plus.ι.mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e)
  exact (isGE_iff _ _).mp (TStructure.t.isGE_of_iso u r)

end IsoComm.V23.DepthPush
