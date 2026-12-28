import Proof.V24DepthInputOpen
import Proof.V24DepthInputCharts
import Proof.V24DepthInputProducts
import Proof.V23GeometricSelect

/-!
# Ideals on affine opens and their geometric stalks

An affine chart identifies the support of a subscheme with the zero
locus of its coordinate ideal. When the latter is a plane family ideal,
this computes the geometric projective dimension both on and off the
family, for the original ambient structure sheaf.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open AlgebraicGeometry CategoryTheory V19.Hilb V19.Hilb.Affine Scheme.Modules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 105000

variable {X : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ X) [IsOpenImmersion j]
  (p : PrimeSpectrum A)

omit [IsOpenImmersion j] in
lemma support_chart (D : X.IdealSheafData) (I : Ideal A)
    (h : (D.comap j).ideal ⟨⊤,isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso A).inv.hom) :
    j p ∈ D.support ↔ I ≤ p.asIdeal := by
  have ht : p ∈ (D.comap j).support ↔ j p ∈ D.support := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  rw [← ht, Scheme.IdealSheafData.mem_support_iff_of_mem
    (U:=⟨⊤,isAffineOpen_top _⟩) (by exact Set.mem_univ _), h]
  have he : (↑(I.map (Scheme.ΓSpecIso A).inv.hom) : Set Γ(Spec A,⊤)) =
      (Scheme.ΓSpecIso A).inv '' (I : Set A) :=
    Ideal.map_eq_image_of_surjective _
      (ConcreteCategory.bijective_of_isIso (C:=CommRingCat) (Scheme.ΓSpecIso A).inv).2
  rw [he, Spec_zeroLocus_eq_zeroLocus]
  rfl

def point_ideal (M : X.Modules) [M.IsQuasicoherent] (I : Ideal A)
    (e : Sec j M ≃ₗ[A] I) :
    (Support.point p).obj (M.restrict j) ≅
      ModuleCat.of (Localization.AtPrime p.asIdeal) (atPoint p.asIdeal I) :=
  (stalk_iso p (M.restrict j)).symm ≪≫
    (local_equiv p.asIdeal (M:=Sec j M) (N:=ModuleCat.of A I) e).toModuleIso ≪≫
      ((LocalizedModule.equivTensorProduct p.asIdeal.primeCompl I).trans
        (External.pull (Localization.AtPrime p.asIdeal) I)).toModuleIso

lemma unit_dimension {B : Type} [CommRing B] [Nontrivial B] :
    projectiveDimension (ModuleCat.of B (⊤ : Ideal B)) = 0 :=
  (projectiveDimension_eq_of_iso
    (Submodule.topEquiv (R:=B) (M:=B)).toModuleIso).trans
    (ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of B B))

theorem geometric_dimension [IsNoetherianRing A] (M : X.Modules) [M.IsQuasicoherent]
    (D : X.IdealSheafData) (I : Ideal A)
    (h : (D.comap j).ideal ⟨⊤,isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso A).inv.hom)
    (e : Sec j M ≃ₗ[A] I) (hc : PlaneIdeal I) :
    projectiveDimension ((Support.linearStalk (j p)).obj M) =
      if j p ∈ D.support then 1 else 0 := by
  rw [affine_dimension j p M, projectiveDimension_eq_of_iso (point_ideal j p M I e)]
  by_cases hs : j p ∈ D.support
  · rw [ite_eq_left hs]
    exact (hc.at_prime p.asIdeal ((support_chart j p D I h).mp hs)).2
  · have ht : atPoint p.asIdeal I = ⊤ := by
      apply not_ne_iff.mp
      exact mt (fun hh => (support_chart j p D I h).mpr ((proper_at_iff p.asIdeal I).mp hh)) hs
    rw [ite_eq_right hs,ht]
    exact unit_dimension

end IsoComm.V23.DepthInput
