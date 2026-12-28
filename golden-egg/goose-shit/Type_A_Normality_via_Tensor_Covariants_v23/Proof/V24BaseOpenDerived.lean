import Proof.V24BaseOpenResolution
import Proof.V23PushforwardExtend

/-!
# Geometric meaning of the two-term resolution

Extension from natural to integer degrees commutes with the exact
restriction functor. This connects the termwise computation directly
to the bounded-below geometric objects used for the rank filtration.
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
open scoped ZeroObject

variable (U : (Parts.space n m).Opens)

def represent : cov U ≅ derive.obj (chains U) :=
  ((Integral.exactIso (restrictFunctor U.ι)).app (Comparison.covPlus n m)).symm ≪≫
    (restrictFunctor U.ι).mapDerivedCategoryFactors.app
      (IsoComm.V23.Affine.sheafify (R:=Sheaves.ring n m) (C n m)) ≪≫
    Q.mapIso (IsoComm.V23.Affine.extendIso (restrictTo U) (C n m)).symm

def clear_model (h : U ≤ clear n m) :
    cov U ≅ derive.obj (two (0 : raw U ⟶ 0)) :=
  represent U ≪≫ derive.mapIso (clearTerms U h)

variable (k : Fin m) (i : Fin n)

def isolated_model (h : U ≤ isolated k i) :
    cov U ≅ derive.obj (two (restrictedRows k i U).g) :=
  represent U ≪≫ derive.mapIso (isolatedTerms k i U h)

def kernelMap (h : U ≤ isolated k i) :
    (CochainComplex.single₀ _).obj (ideals k i U) ⟶ chains U :=
  augmentation (restrictedRows k i U) ≫ (isolatedTerms k i U h).inv

theorem kernelMap_zero (h : U ≤ isolated k i) :
    (kernelMap U k i h).f 0 ≫ (firstTerm U).hom = (restrictedRows k i U).f := by
  rw [kernelMap, HomologicalComplex.comp_f, augmentation_zero, Category.assoc]
  change (restrictedRows k i U).f ≫ (firstTerm U).inv ≫ (firstTerm U).hom = _
  rw [Iso.inv_hom_id,Category.comp_id]

theorem kernelMap_quasi (h : U ≤ isolated k i) : QuasiIso (kernelMap U k i h) := by
  have := augmentation_quasi _ (restricted_exact k i U)
  unfold kernelMap
  infer_instance

def kernel_resolution (h : U ≤ isolated k i) :
    (singleFunctor _ 0).obj (ideals k i U) ≅ cov U :=
  resolve (restrictedRows k i U) (restricted_exact k i U) ≪≫
    (isolated_model U k i h).symm


end IsoComm.V23.BaseOpen
