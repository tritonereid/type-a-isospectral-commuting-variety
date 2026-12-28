import Proof.V24PageQuot

/-! # Representatives for homology of a short complex of modules -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

variable (S : ShortComplex (ModuleCat.{0} R))

def homologyClass : S.g.hom.ker →ₗ[R] S.homology :=
  (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

lemma homologyClass_surj : Function.Surjective (homologyClass S) :=
  (ModuleCat.epi_iff_surjective (S.moduleCatCyclesIso.inv ≫ S.homologyπ)).mp inferInstance

lemma homologyClass_zero (x : S.g.hom.ker) :
    homologyClass S x = 0 ↔ x.val ∈ S.f.hom.range := by
  change (S.moduleCatCyclesIso.inv ≫ S.homologyπ) x = 0 ↔ _
  rw [S.moduleCatCyclesIso_inv_π,ModuleCat.comp_apply]
  have hi := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.inv).mp inferInstance
  rw [← map_zero (ConcreteCategory.hom S.moduleCatHomologyIso.inv),hi.eq_iff]
  change Submodule.Quotient.mk x = (0 : S.g.hom.ker ⧸ S.moduleCatToCycles.range) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩, fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩

lemma homologyClass_nat {T : ShortComplex (ModuleCat.{0} R)} (u : S ⟶ T)
    (x : S.g.hom.ker) (y : T.g.hom.ker) (h : u.τ₂ x.val = y.val) :
    ShortComplex.homologyMap u (homologyClass S x) = homologyClass T y := by
  have he : ShortComplex.cyclesMap u (S.moduleCatCyclesIso.inv x) = T.moduleCatCyclesIso.inv y := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,ModuleCat.comp_apply,
      ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv S.iCycles, S.moduleCatCyclesIso_inv_iCycles,
      ← ModuleCat.comp_apply T.moduleCatCyclesIso.inv T.iCycles, T.moduleCatCyclesIso_inv_iCycles]
    exact h
  change ShortComplex.homologyMap u ((S.moduleCatCyclesIso.inv ≫ S.homologyπ) x) =
    (T.moduleCatCyclesIso.inv ≫ T.homologyπ) y
  rw [ModuleCat.comp_apply,← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,
    ModuleCat.comp_apply, he, ModuleCat.comp_apply]

end IsoComm.V23.Page
