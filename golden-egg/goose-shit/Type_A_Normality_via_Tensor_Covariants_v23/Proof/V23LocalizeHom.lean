import Proof.V23Restriction

/-! # Localization on cohomology over a principal affine open -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}


variable (r : R)

abbrev localize := tilde.functor R ⋙ sec (R := R) (basicOpen r)

def loc : 𝟭 (ModuleCat.{0} R) ⟶ localize r where
  app M := tilde.toOpen M (basicOpen r)
  naturality _ _ f := (tilde.toOpen_map_app f _).symm

lemma loc_map {M N : ModuleCat.{0} R} (f : M ⟶ N) :
    ((localize r).map f).hom =
    IsLocalizedModule.map (.powers r) (tilde.toOpen M (basicOpen r)).hom
      (tilde.toOpen N (basicOpen r)).hom f.hom := by
  apply IsLocalizedModule.linearMap_ext (.powers r)
    (tilde.toOpen M (basicOpen r)).hom (tilde.toOpen N (basicOpen r)).hom
  rw [IsLocalizedModule.map_comp]
  exact congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app f (basicOpen r))

instance preserves_loc : (localize r).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S h
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  change Function.Exact ((localize r).map S.f).hom ((localize r).map S.g).hom
  rw [loc_map, loc_map]
  exact IsLocalizedModule.map_exact (.powers r)
    (tilde.toOpen S.X₁ (basicOpen r)).hom (tilde.toOpen S.X₂ (basicOpen r)).hom
    (tilde.toOpen S.X₃ (basicOpen r)).hom S.f.hom S.g.hom h

open HomologicalComplex

def toBasic (L : CochainComplex (ModuleCat.{0} R) ℕ) :
    L ⟶ ((localize r).mapHomologicalComplex _).obj L :=
  (NatTrans.mapHomologicalComplex (loc r) _).app L

theorem loc_cohomology (L : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) :
    IsLocalizedModule.Away r (homologyMap (toBasic r L) i).hom := by
  let S := (shortComplexFunctor _ _ i).obj L
  change IsLocalizedModule.Away r (ShortComplex.homologyMap (S.mapNatTrans (loc r))).hom
  rw [ShortComplex.homologyMap_mapNatTrans]
  let G := localize r
  have : IsLocalizedModule (.powers r) (((loc r).app S.homology ≫
      (S.mapHomologyIso G).inv).hom) :=
    IsLocalizedModule.of_linearEquiv (.powers r)
      (tilde.toOpen S.homology (basicOpen r)).hom (S.mapHomologyIso G).symm.toLinearEquiv
  exact IsLocalizedModule.of_linearEquiv_right (.powers r)
    (((loc r).app S.homology ≫ (S.mapHomologyIso G).inv).hom)
    (S.mapHomologyIso (𝟭 _)).toLinearEquiv

end IsoComm.V23.Affine
