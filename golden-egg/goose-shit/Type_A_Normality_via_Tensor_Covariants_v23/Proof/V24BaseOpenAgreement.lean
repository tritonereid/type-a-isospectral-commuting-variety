import Proof.V24BaseOpenDerived

/-!
# Restricted geometric direct image and the comparison in degree zero

The ordering coordinates exist on every open. Under them the
comparison is the identity on the module of sections of the union
ideal indexed by the orderings. On an individual patch the ambient
inclusion becomes the inclusion of the corresponding diagonal ideal.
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
variable (U : (Parts.space n m).Opens)

abbrev geometric := ((Support.onOpen U).obj (Comparison.transformPlus n m)).obj
abbrev HG (a : ℤ) := (homologyFunctor _ a).obj (geometric U)

def compareOn : cov U ≅ geometric U :=
  DerivedCategory.Plus.ι.mapIso ((Support.onOpen U).mapIso (Layers.comparison n m))

def geoZero : HG U 0 ≅ unionRows U :=
  (Ringed.exactCohomology (restrictFunctor U.ι) 0).app (Comparison.transformPlus n m) ≪≫
    (restrictFunctor U.ι).mapIso (readPush n m)

theorem coordinates :
    (homologyFunctor _ 0).map (compareOn U).hom ≫ (geoZero U).hom = (zeroIso U).hom := by
  let F := restrictFunctor U.ι
  let e := Ringed.exactCohomology F 0
  have he : (homologyFunctor _ 0).map (compareOn U).hom ≫
      (e.app (Comparison.transformPlus n m)).hom =
      (e.app (Comparison.covPlus n m)).hom ≫
      F.map ((homologyFunctor _ 0).map (geometricComparison n m).hom) :=
    e.hom.naturality (Layers.comparison n m).hom
  change _ ≫ (e.app (Comparison.transformPlus n m)).hom ≫ F.map (readPush n m).hom = _
  rw [← Category.assoc,he,Category.assoc,← F.map_comp,ambient_coordinates]
  change (e.app (Comparison.covPlus n m)).hom ≫
    F.map ((IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (C n m)).hom ≫ _) = _
  rw [F.map_comp]
  exact (Category.assoc _ _ _).symm

theorem geo_torsion_free : TorsionFree (HG U 0) :=
  transfer (geoZero U) (union_torsion_free U)

def geoEmbed : HG U 0 ⟶ free U := (geoZero U).hom ≫ unionMap U ≫ (freeRows U).hom

instance geoEmbed_mono : Mono (geoEmbed U) := by unfold geoEmbed; infer_instance

theorem embedded :
    (homologyFunctor _ 0).map (compareOn U).hom ≫ geoEmbed U = embed U := by
  rw [geoEmbed,← Category.assoc,coordinates]
  rfl

instance geo_nonnegative : (geometric U).IsGE 0 :=
  TStructure.t.isGE_of_iso (compareOn U) 0

theorem geo_upper (hu : U ≤ charts n m) : (geometric U).IsLE 0 :=
  letI := upper U hu
  TStructure.t.isLE_of_iso (compareOn U) 0


end IsoComm.V23.BaseOpen
