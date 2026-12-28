import Proof.V19CxFrameQuot
import Proof.V19CxFrameCover

/-!
# A monomial basis persists on a principal neighborhood
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct
variable (W : Submonoid T) (I : Ideal (Plane T)) (b : Box m)

lemma project_loc (x : LocalizedModule W (Fin m → T)) :
    quotientLoc W I (LocalizedModule.map W (project I b) x) =
      project (baseIdeal (Localization W) I) b (vectorLoc W m x) := by
  obtain ⟨w,rfl⟩ := (toFractionTensor W _).surjective x
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,map_add,hu,hv]
  | tmul r v =>
    rw [toFractionTensor_tmul,map_smul,map_smul,map_smul,map_smul,LocalizedModule.map_mk,
      project_eq,quotientLoc_mk,vectorLoc_mk,project_eq,map_combine]

theorem localized_basis :
    BasisAt (baseIdeal (Localization W) I) b ↔
      Function.Bijective (LocalizedModule.map W (project I b)) := by
  rw [basis_iff]
  have e : (quotientLoc W I) ∘ (LocalizedModule.map W (project I b)) =
      project (baseIdeal (Localization W) I) b ∘ vectorLoc W m := funext (project_loc W I b)
  exact ((Function.Bijective.of_comp_iff _ (vectorLoc W m).bijective).symm.trans
    ((congrArg Function.Bijective e.symm).to_iff.trans
      (Function.Bijective.of_comp_iff' (quotientLoc W I).bijective _)))

theorem basis_neighborhood [Module.FinitePresentation T (Plane T ⧸ I)]
    (P : Ideal T) [P.IsPrime] (h : BasisAt (baseIdeal (Localization.AtPrime P) I) b) :
    ∃ s ∉ P, BasisAt (baseIdeal (Localization.Away s) I) b := by
  have h' := (localized_basis P.primeCompl I b).mp h
  obtain ⟨g,hg,he⟩ := Module.FinitePresentation.exists_notMem_bijective (project I b) P
    (LocalizedModule.mkLinearMap P.primeCompl _) (LocalizedModule.mkLinearMap P.primeCompl _)
    ((IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective _ _).mpr h')
  exact ⟨g,hg,(localized_basis (.powers g) I b).mpr he⟩

end IsoComm.V19.Hilb.Frame

