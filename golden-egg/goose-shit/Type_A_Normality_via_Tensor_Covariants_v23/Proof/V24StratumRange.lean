import Proof.V23Strata
import Proof.V23SupportKernel

/-! # The complement of a stratum inside its open layer -/

noncomputable section
namespace IsoComm.V23.Parts
open V19 V19.Stratum V19.Cx Coloring MvPolynomial
open CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

def away : (U n m s.rank).toScheme.Opens :=
  (U n m s.rank).ι ⁻¹ᵁ Support.apart (R:=CommRingCat.of (TestPoly n m)) s.diagonal

theorem range_diagonal :
    Set.range (diagonalMap s) = zeroLocus (s.diagonal : Set (TestPoly n m)) := by
  rw [ker_select]
  exact range_comap_of_surjective _ (select s).toRingHom
    (rename_surjective _ (coords_onto s))

theorem incl_app (z : (openPart s).toScheme) :
    (U n m s.rank).ι (inclusion s z) = diagonalMap s ((openPart s).ι z) := by
  rw [← Scheme.Hom.comp_apply,inclusion,morphismRestrict_ι,Scheme.Hom.comp_apply]
  rfl

theorem complement :
    (away s : Set (U n m s.rank).toScheme) = (Set.range (inclusion s))ᶜ := by
  ext x
  change ¬(U n m s.rank).ι x ∈ zeroLocus (s.diagonal : Set (TestPoly n m)) ↔ ¬ _
  rw [← range_diagonal]
  apply not_congr
  constructor
  · rintro ⟨p,hp⟩
    have h : p ∈ openPart s := by
      change diagonalMap s p ∈ U n m s.rank
      rw [hp]
      exact x.property
    exact ⟨⟨p,h⟩,(U n m s.rank).ι.isOpenEmbedding.injective ((incl_app s _).trans hp)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(incl_app s z).symm⟩

theorem range_stratum :
    Set.range (fun z : (openPart s).toScheme => (U n m s.rank).ι (inclusion s z)) = s.locus := by
  ext x
  rw [s.locus_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(inclusion s z).property, by
      change (U n m s.rank).ι (inclusion s z) ∈ zeroLocus ↑s.diagonal
      erw [incl_app]
      exact embed_closed s ((openPart s).ι z)⟩
  · rintro ⟨hU,hp⟩
    obtain ⟨p,rfl⟩ := (show x ∈ Set.range (diagonalMap s) from (range_diagonal s).symm ▸ hp)
    exact ⟨⟨p,hU⟩,incl_app s _⟩

end IsoComm.V23.Parts
