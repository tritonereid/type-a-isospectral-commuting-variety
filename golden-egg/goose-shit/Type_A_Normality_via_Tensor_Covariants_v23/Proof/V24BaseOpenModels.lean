import Proof.V24BaseOpenAgreement

/-!
# Derived local models in the base case of Proposition 5.1

Each geometric object has its own isomorphism to the one-term model.
The normalized comparison acts as the identity under these maps. The
degree-zero isomorphisms are those computed on the kernel coefficients.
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
open V19.Postnikov

variable (U : (Parts.space n m).Opens) (h : U ≤ charts n m) {M : U.toScheme.Modules}
    (e : unionRows U ≅ M)

def singleC (h : U ≤ charts n m) (e : unionRows U ≅ M) :
    cov U ≅ (singleFunctor _ 0).obj M :=
  letI := upper U h
  pureIso 0 (cov U) ≪≫ (singleFunctor _ 0).mapIso (zeroIso U ≪≫ e)

def singleG (h : U ≤ charts n m) (e : unionRows U ≅ M) :
    geometric U ≅ (singleFunctor _ 0).obj M :=
  letI := geo_upper U h
  pureIso 0 (geometric U) ≪≫ (singleFunctor _ 0).mapIso (geoZero U ≪≫ e)

theorem comparison_on_model :
    (compareOn U).hom ≫ (singleG U h e).hom = (singleC U h e).hom := by
  have := upper U h
  have := geo_upper U h
  simp only [singleG,singleC,Iso.trans_hom,Functor.mapIso_hom]
  rw [pureIso_natural_assoc,← Functor.map_comp,← Category.assoc
    ((homologyFunctor _ 0).map (compareOn U).hom),coordinates]

theorem reads_coordinate :
    (homologyFunctor _ 0).map (singleC U h e).hom ≫
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app M = (zeroIso U).hom ≫ e.hom := by
  have := upper U h
  let q := (zeroIso U ≪≫ e).hom
  have he : (homologyFunctor _ 0).map ((singleFunctor _ 0).map q) ≫
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app M =
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app (HC U 0) ≫ q :=
    (singleFunctorCompHomologyFunctorIso _ 0).hom.naturality q
  rw [singleC,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc,he,
    ← Category.assoc,pureIso_homology,Category.id_comp]
  rfl

theorem reads_geometric :
    (homologyFunctor _ 0).map (singleG U h e).hom ≫
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app M = (geoZero U).hom ≫ e.hom := by
  rw [← cancel_epi ((homologyFunctor _ 0).map (compareOn U).hom), ← Category.assoc,
    ← Functor.map_comp, comparison_on_model,reads_coordinate, ← Category.assoc
      ((homologyFunctor _ 0).map (compareOn U).hom),coordinates]

def covFirst (n m : ℕ) :
    cov (Parts.U n m 1) ≅ (singleFunctor _ 0).obj (unionRows (Parts.U n m 1)) :=
  singleC _ (first_covered n m) (Iso.refl _)

def geoFirst (n m : ℕ) :
    geometric (Parts.U n m 1) ≅ (singleFunctor _ 0).obj (unionRows (Parts.U n m 1)) :=
  singleG _ (first_covered n m) (Iso.refl _)

lemma clear_chart (n m : ℕ) : clear n m ≤ charts n m := le_sup_left

def awayCoordinates (n m : ℕ) : unionRows (clear n m) ≅ free (clear n m) :=
  letI := union_iso (clear n m) le_rfl
  asIso (unionMap (clear n m)) ≪≫ freeRows _

def covAway (n m : ℕ) :
    cov (clear n m) ≅ (singleFunctor _ 0).obj (free (clear n m)) :=
  singleC _ (clear_chart n m) (awayCoordinates n m)

def geoAway (n m : ℕ) :
    geometric (clear n m) ≅ (singleFunctor _ 0).obj (free (clear n m)) :=
  singleG _ (clear_chart n m) (awayCoordinates n m)

variable (k : Fin m) (i : Fin n)

lemma patch_chart : patch k i ≤ charts n m :=
  (patch_first k i).trans (first_covered n m)

def patchCoordinates : unionRows (patch k i) ≅ ideals k i (patch k i) :=
  letI := ideal_iso k i (patch k i) (inf_le_left.trans inf_le_left)
  asIso (idealMap k i (patch k i))

def covPatch : cov (patch k i) ≅ (singleFunctor _ 0).obj (ideals k i (patch k i)) :=
  singleC _ (patch_chart k i) (patchCoordinates k i)

def geoPatch : geometric (patch k i) ≅ (singleFunctor _ 0).obj (ideals k i (patch k i)) :=
  singleG _ (patch_chart k i) (patchCoordinates k i)


end IsoComm.V23.BaseOpen
