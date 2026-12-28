import Proof.V19CovGeoScheme

/-!
# Formula (4) for the scheme-theoretic fibre over a prime
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
variable {n m : ℕ}

set_option backward.isDefEq.respectTransparency false in
def fiberGeoIso (p : PrimeSpectrum (R n m)) :
    (pr₂ n m).fiber p ≅ geo n m p.asIdeal.ResidueField := by
  refine pullbackSymmetry _ _ ≪≫ pullback.congrHom
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of (R n m)) p).symm rfl ≪≫ ?_
  exact asIso <| pullback.map _ _ _ _ (Spec.map (Scheme.Spec.residueFieldIso (.of (R n m)) p).inv)
    (𝟙 _) (𝟙 _) (by simp [overPoint]) (by simp)

theorem dimension_fiber (p : PrimeSpectrum (R n m)) :
    topologicalKrullDim ((pr₂ n m).fiber p) = (↑(PrimeStratum p.asIdeal).pfiber : WithBot ℕ∞) := by
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (fiberGeoIso p).hom.homeomorph.isHomeomorph).trans
    ((dimension_reduction _).symm.trans (dimension_at_prime p.asIdeal p.asIdeal.ResidueField))

theorem dimension_reduced_fiber (p : PrimeSpectrum (R n m)) :
    topologicalKrullDim ((pr₂ n m).fiber p).nilradical.subscheme =
      (↑(PrimeStratum p.asIdeal).pfiber : WithBot ℕ∞) := by
  rw [dimension_reduction,dimension_fiber]

end IsoComm.V19.Hilb.Glued
