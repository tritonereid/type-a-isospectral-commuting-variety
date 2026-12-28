import Proof.V24BaseOpenPure
import Proof.V24InductionGlobal

/-!
# Proposition 5.1 on U₁ and extension by the geometric induction

Use the two degree bounds and the orderings in the kernels to start
the induction with an equivariant isomorphism. Only the final theorem
in this file identifies it with the normalization from the separate
comparison argument.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open V19.Hyper V19.Hilb.External Sheaves

def directFirst (n m : ℕ) :
    Layers.term n m 1 .covariants ≅ Layers.term n m 1 .transform :=
  DerivedCategory.Plus.ι.preimageIso (baseMap (Parts.U n m 1) le_sup_left)

theorem direct_image (n m : ℕ) :
    DerivedCategory.Plus.ι.map (directFirst n m).hom =
      (baseMap (Parts.U n m 1) le_sup_left).hom := by
  rw [directFirst,Functor.preimageIso_hom,Functor.map_preimage]

theorem direct_compatible (n m : ℕ) :
    Induction.compatible (k:=.covariants) (l:=.transform) (Induction.here n m 1)
      (directFirst n m).hom := by
  intro x
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp,direct_image]
  rcases x with σ | q
  · exact baseMap_equivariant (Parts.U n m 1) le_sup_left (.inr σ)
  · exact baseMap_equivariant (Parts.U n m 1) le_sup_left (.inl q)

theorem direct_coordinates (n m : ℕ) :
    (homologyFunctor _ 0).map (DerivedCategory.Plus.ι.map (directFirst n m).hom) ≫
      (geoZero (Parts.U n m 1)).hom = (zeroIso (Parts.U n m 1)).hom := by
  rw [direct_image,baseMap_coordinates]

/-- The initial comparison above suffices to run both geometric inductions. -/
theorem direct_extension (hn : 1 ≤ n + m) :
    ∃! g : Layers.object n m .covariants ≅ Layers.object n m .transform,
      (Induction.here n m 1).mapIso g = directFirst n m ∧
        Induction.compatible (k:=.covariants) (l:=.transform) (𝟭 (Induction.ambient n m)) g.hom :=
  Induction.iso (k:=.covariants) (l:=.transform) hn (by decide)
    (directFirst n m) (direct_compatible n m)

/-- A separate consistency check with the globally constructed comparison. -/
theorem direct_agrees (n m : ℕ) : directFirst n m = Layers.compare n m 1 := by
  apply Iso.ext
  apply DerivedCategory.Plus.ι.map_injective
  rw [direct_image]
  exact (baseMap_unique (Parts.U n m 1) le_sup_left (coordinates _)).symm


end IsoComm.V23.BaseOpen
