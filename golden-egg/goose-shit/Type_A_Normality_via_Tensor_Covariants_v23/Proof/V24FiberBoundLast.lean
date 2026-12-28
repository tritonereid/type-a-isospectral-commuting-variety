import Proof.V24FiberBoundGlobal
import Proof.V23AtlasMain
import Proof.V23Descent
import Proof.V23GeometricAffineWide

/-!
# Surjectivity deduced from the geometric degree bound

The cohomology of the actual complex (5) vanishes in its last possible
degree by the short-cover estimate. Transporting this vanishing through
the sheaf comparison and the global section isomorphism gives the
surjectivity step in the proof of Theorem 5.2.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open V19.Cx V19.Hilb V19.Hilb.Glued
variable {n m : ℕ}
open V19.Hilb.Compare Sheaves IsoComm.V23.Last

theorem covariants_top_of_iso (e : covariants n m ≅ push5 n m) (hm : 0 < m) :
    IsZero ((homologyFunctor _ (m : ℤ)).obj (covariants n m)) :=
  (push5_top n m hm).of_iso ((homologyFunctor _ _).mapIso e)

theorem covariants_top (n m : ℕ) (hm : 0 < m) :
    IsZero ((homologyFunctor _ (m : ℤ)).obj (covariants n m)) :=
  covariants_top_of_iso (geometricComparison n m) hm

lemma zero_sections {A : CommRingCat.{0}} {F : (Spec A).Modules} (h : IsZero F) :
    IsZero ((moduleSpecΓFunctor (R:=A)).obj F) :=
  (moduleSpecΓFunctor (R:=A)).map_isZero h

theorem affine_top_of_iso (e : covariants n m ≅ push5 n m) (hm : 0 < m) :
    IsZero (Hyper.H (C n m) m) :=
  (zero_sections (A:=ring n m) (covariants_top_of_iso e hm)).of_iso
    (Affine.canonical (R:=ring n m) (m : ℤ) (C n m))

theorem affine_top (n m : ℕ) (hm : 0 < m) :
    IsZero (Hyper.H (C n m) m) := affine_top_of_iso (geometricComparison n m) hm

theorem last_surjective (n m : ℕ) :
    Function.Surjective ((covCube n (m+1)).d m) :=
  Last.surj_of_isZero _ (affine_top n (m+1) (Nat.succ_pos _))

abbrev lastArrow (n m : ℕ) :
    ModuleCat.of (R n (m+1)) (term n (m+1) m) ⟶ ModuleCat.of (R n (m+1)) (term n (m+1) (m+1)) :=
  ModuleCat.ofHom ((covCube n (m+1)).d m)

theorem epi_lastArrow (n m : ℕ) : Epi (lastArrow n m) :=
  (ModuleCat.epi_iff_surjective _).mpr (last_surjective n m)

lemma tilde_epi {A : CommRingCat.{0}} {E F : ModuleCat.{0} A} (f : E ⟶ F) [Epi f] :
    Epi ((tilde.functor A).map f) := Functor.map_epi _ _

theorem epi_lastSheaf (n m : ℕ) :
    Epi ((tilde.functor (ring n (m+1))).map (lastArrow n m)) := by
  have := epi_lastArrow n m
  exact tilde_epi (A:=ring n (m+1)) (lastArrow n m)

theorem surjective_sections {A : CommRingCat.{0}} {E F : ModuleCat.{0} A}
    (f : E ⟶ F) [Epi f] :
    Function.Surjective (moduleSpecΓFunctor.map ((tilde.functor A).map f)) := by
  let e := tilde.toTildeΓNatIso (R:=A)
  have h : moduleSpecΓFunctor.map ((tilde.functor A).map f) =
      e.inv.app E ≫ f ≫ e.hom.app F := by
    have he : f ≫ e.hom.app F = e.hom.app E ≫ moduleSpecΓFunctor.map ((tilde.functor A).map f) :=
      e.hom.naturality f
    rw [he, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
  apply (ModuleCat.epi_iff_surjective _).mp
  rw [h]
  infer_instance

theorem last_sections (n m : ℕ) :
    Function.Surjective (moduleSpecΓFunctor.map
      ((tilde.functor (ring n (m+1))).map (lastArrow n m))) := by
  have := epi_lastArrow n m
  exact surjective_sections _

open Cov Coloring Tensors
attribute [local instance] V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid

theorem last_tensor (n m : ℕ) (f : TensorHom n (m+1)) :
    ∃ x : term n (m+1) m, globalTop n (m+1) ((covCube n (m+1)).d m x) = f := by
  obtain ⟨x,hx⟩ := last_surjective n m ((globalTop n (m+1)).symm f)
  exact ⟨x, by rw [hx, LinearEquiv.apply_symm_apply]⟩

/-- Reduction from any sheaf-level comparison to normality, using the
fiber bound and the earlier spanning result for the last differential. -/
theorem normal_of_geometric
    (e : ∀ m : ℕ, covariants n (m+1) ≅ push5 n (m+1)) :
    IsIntegrallyClosed (Coord n) :=
  normal_of_top (V19.lemma13 n) fun m =>
    Last.top_of_surj (Last.surj_of_isZero _ (affine_top_of_iso (e m) (Nat.succ_pos _)))

theorem normal_via_geometric (n : ℕ) : IsIntegrallyClosed (Coord n) :=
  normal_of_geometric fun m => geometricComparison n (m+1)

end IsoComm.V23.FiberBound
