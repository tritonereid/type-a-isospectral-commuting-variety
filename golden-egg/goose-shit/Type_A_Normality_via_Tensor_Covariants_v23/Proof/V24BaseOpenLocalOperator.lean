import Proof.V24BaseOpenSheafOperator

/-!
# Restriction of degree-zero coordinates and operators on arbitrary opens

The construction uses no global comparison of the derived objects.
It is obtained from exactness of the restriction functor.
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

def baseZero : HC U 0 ≅ HG U 0 :=
  (Ringed.exactCohomology (restrictFunctor U.ι) 0).app (Comparison.covPlus n m) ≪≫
    (restrictFunctor U.ι).mapIso (ambientBase n m) ≪≫
    ((Ringed.exactCohomology (restrictFunctor U.ι) 0).app (Comparison.transformPlus n m)).symm

abbrev covOp (a : Compare.Action n m) : Comparison.covPlus n m ⟶ Comparison.covPlus n m :=
  ObjectProperty.homMk (operator (ca a))

abbrev pushOp (a : Compare.Action n m) :
    Comparison.transformPlus n m ⟶ Comparison.transformPlus n m :=
  ObjectProperty.homMk (geoAct a)

abbrev opC (a : Compare.Action n m) : cov U ⟶ cov U :=
  DerivedCategory.Plus.ι.map ((Support.onOpen U).map (covOp a))

abbrev opG (a : Compare.Action n m) : geometric U ⟶ geometric U :=
  DerivedCategory.Plus.ι.map ((Support.onOpen U).map (pushOp a))

theorem baseZero_equivariant (a : Compare.Action n m) :
    (homologyFunctor _ 0).map (opC U a) ≫ (baseZero U).hom =
      (baseZero U).hom ≫ (homologyFunctor _ 0).map (opG U a) := by
  let F := restrictFunctor U.ι
  let e := Ringed.exactCohomology F 0
  have h : (homologyFunctor _ 0).map (opC U a) ≫ (e.app (Comparison.covPlus n m)).hom =
      (e.app (Comparison.covPlus n m)).hom ≫ F.map ((homologyFunctor _ 0).map (operator (ca a))) :=
    e.hom.naturality (covOp a)
  have k : (homologyFunctor _ 0).map (opG U a) ≫ (e.app (Comparison.transformPlus n m)).hom =
      (e.app (Comparison.transformPlus n m)).hom ≫ F.map ((homologyFunctor _ 0).map (geoAct a)) :=
    e.hom.naturality (pushOp a)
  apply transfer_op _ _ _ h k
  rw [Functor.mapIso_hom,← Functor.map_comp,← Functor.map_comp,ambient_equivariant]

theorem baseZero_coordinates :
    (baseZero U).hom ≫ (geoZero U).hom = (zeroIso U).hom := by
  let F := restrictFunctor U.ι
  let e := Ringed.exactCohomology F 0
  change _ ≫ (e.app (Comparison.transformPlus n m)).hom ≫ F.map (readPush n m).hom = _
  rw [baseZero,transfer_read,Functor.mapIso_hom,← Functor.map_comp,ambientBase_coordinates]
  change (e.app (Comparison.covPlus n m)).hom ≫
    F.map ((IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (C n m)).hom ≫ _) = _
  rw [F.map_comp]
  exact (Category.assoc _ _ _).symm


end IsoComm.V23.BaseOpen
