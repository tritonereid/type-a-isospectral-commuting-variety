import Proof.V24BaseOpenTerms
import Proof.V24LayerFirst

/-!
# Cohomology on the open charts

Exactness of the restriction functor and of affine realization identifies
cohomology of the restricted derived object with cohomology of the
termwise restriction. In degree zero this gives the ideal of the union of
the mixed diagonals, once for each ordering.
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
open V19.Hyper
variable (U : (Parts.space n m).Opens)

abbrev cov := ((Support.onOpen U).obj (Comparison.covPlus n m)).obj

abbrev HC (a : ℤ) := (homologyFunctor _ a).obj (cov U)

def restrictionIso (a : ℤ) :
    HC U a ≅ (restrictTo U).obj ((homologyFunctor _ a).obj (Hyper.image (C n m))) :=
  (Ringed.exactCohomology (restrictFunctor U.ι) a).app (Comparison.covPlus n m) ≪≫
    (restrictFunctor U.ι).mapIso
      (IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) a (C n m))

def chainIso (d : ℕ) : HC U (d:ℤ) ≅ (chains U).homology d :=
  restrictionIso U d ≪≫ (restrictTo U).mapIso (Hyper.homologyIso (C n m) d) ≪≫
    (((C n m).sc d).mapHomologyIso (restrictTo U)).symm

def zeroIso : HC U 0 ≅ unionRows U :=
  restrictionIso U 0 ≪≫ (restrictTo U).mapIso (cglobal n m).symm.toModuleIso

instance nonnegative : (cov U).IsGE 0 :=
  (isGE_iff _ _).mpr fun a ha =>
    ((restrictTo U).map_isZero (isZero_of_isGE (Hyper.image (C n m)) 0 a ha)).of_iso
      (restrictionIso U a)

theorem positive_zero (d : ℕ) (h : IsZero (terms U d)) : IsZero (HC U d) :=
  (HomologicalComplex.ExactAt.of_isZero (K:=chains U) (i:=d) h).isZero_homology.of_iso
    (chainIso U d)

theorem nonpositive_clear (h : U ≤ clear n m) : (cov U).IsLE 0 := by
  refine (isLE_iff _ _).mpr ?_
  intro a ha
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  exact positive_zero U d (clear_vanishing U h d (by omega))

variable (k : Fin m) (i : Fin n)

theorem first_epi (h : U ≤ isolated k i) : Epi ((chains U).d 0 1) := by
  have := read_iso k i U h
  have : Epi (restrictedRows k i U).g := (restricted_exact k i U).epi_g
  have eq : (chains U).d 0 1 =
      (firstTerm U).hom ≫ (restrictedRows k i U).g ≫ inv (readMap k i U) := by
    rw [← cancel_mono (readMap k i U),← square,Category.assoc,Category.assoc,
      IsIso.inv_hom_id,Category.comp_id]
  rw [eq]
  infer_instance

theorem one_zero (h : U ≤ isolated k i) : IsZero (HC U 1) := by
  have he : (chains U).ExactAt 1 := by
    apply ((chains U).exactAt_iff' 0 1 2 ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl)).mpr
    exact (((chains U).sc' 0 1 2).exact_iff_epi
      ((isolated_vanishing k i U h 2 (by decide)).eq_of_tgt _ _)).mpr (first_epi U k i h)
  exact he.isZero_homology.of_iso (chainIso U 1)

theorem nonpositive_isolated (h : U ≤ isolated k i) : (cov U).IsLE 0 := by
  refine (isLE_iff _ _).mpr ?_
  intro a ha
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  by_cases hd : d = 1
  · subst d
    exact one_zero U k i h
  exact positive_zero U d (isolated_vanishing k i U h d (by omega))


end IsoComm.V23.BaseOpen
