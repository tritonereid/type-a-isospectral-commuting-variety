import Proof.V24AffOrigin

/-!
# An acyclicity test using ordinary injective resolutions

The hypothesis is a quasi-isomorphism on complexes indexed by the
natural numbers. Extension by zero identifies it with the map
computing the same derived comparison on integer-indexed complexes.
-/

noncomputable section
namespace IsoComm.V23.AffineDerived
open CategoryTheory CategoryTheory.Limits DerivedCategory
open Integral McKay
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 75000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

open HomologicalComplex V19.Cech
open ComplexShape (embeddingUpNat)

variable (F : C ⥤ D) [F.Additive]

theorem extend_quasi {K L : CochainComplex C ℕ} (f : K ⟶ L)
    (h : QuasiIso ((F.mapHomologicalComplex _).map f)) :
    QuasiIso ((F.mapHomologicalComplex _).map (extendMap f embeddingUpNat)) := by
  rw [← quasiIso_iff_comp_left (Affine.extendIso F K).hom,
    ← (Affine.extendIso_natural F f).w]
  infer_instance

variable {M : C} (I : InjectiveResolution M)

theorem extended (h : QuasiIso ((F.mapHomologicalComplex _).map I.ι)) :
    QuasiIso ((F.mapHomologicalComplex _).map I.ι') := by
  rw [InjectiveResolution.ι',Functor.map_comp,quasiIso_iff_comp_left]
  exact extend_quasi F I.ι h

theorem acyclic_of_quasi [EnoughInjectives C]
    (h : QuasiIso ((F.mapHomologicalComplex _).map I.ι)) : Acyclic F M := by
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj (Balance.lifted I)
  let u : singlePlus M ⟶ J := ObjectProperty.homMk I.ι'
  have h₁ := plus_inverts u (inferInstanceAs (QuasiIso I.ι'))
  have h₂ := plus_inverts (F.mapCochainComplexPlus.map u) (extended F I h)
  have : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by unfold J; infer_instance
  unfold Acyclic
  erw [← isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map u)),
    ← F.rightDerivedFunctorPlusUnit.naturality u]
  change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map u) ≫ _)
  infer_instance

end IsoComm.V23.AffineDerived
