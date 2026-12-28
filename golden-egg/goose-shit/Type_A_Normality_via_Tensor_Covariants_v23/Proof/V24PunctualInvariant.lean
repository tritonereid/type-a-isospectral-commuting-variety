import Proof.V24PunctualResidue

/-! # Independence of the geometric field in the dimension formula -/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {n m : ℕ} (P : PrimeSpectrum (R n m)) (K : Type) [Field K]
    [Algebra P.asIdeal.ResidueField K]

/-- Every extension of the algebraic residue field inherits a complex structure. -/
abbrev inheritedComplex : Algebra ℂ K :=
  ((algebraMap P.asIdeal.ResidueField K).comp (algebraMap ℂ P.asIdeal.ResidueField)).toAlgebra

/-- The dimension of the base-changed scheme fiber agrees with the
dimension of the scheme fiber over its residue field. -/
theorem extended_dimension_invariant :
    topologicalKrullDim (extendedFiber P K) = topologicalKrullDim ((Glued.pr₂ n m).fiber P) := by
  let := inheritedComplex P K
  let : IsScalarTower ℂ P.asIdeal.ResidueField K := .of_algebraMap_eq fun _ => rfl
  let : Algebra (R n m) K := (pointAt P K).toRingHom.toAlgebra
  let : IsScalarTower (R n m) P.asIdeal.ResidueField K := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower ℂ (R n m) K := .of_algebraMap_eq fun x => ((pointAt P K).commutes x).symm
  let e := (Over.forget _).mapIso (geometricFiberIso P K)
  rw [Glued.dimension_fiber]
  exact (Glued.dimension_reduction _).symm.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (Glued.dimension_at_prime P.asIdeal K))

theorem geometric_dimension_prime :
    topologicalKrullDim (geometricFiber P K).left =
      (↑(PrimeStratum P.asIdeal).pfiber : WithBot ℕ∞) :=
  (Glued.dimension_reduction _).trans
    ((extended_dimension_invariant P K).trans (Glued.dimension_fiber P))

variable [Algebra ℂ K] [IsScalarTower ℂ P.asIdeal.ResidueField K]

theorem geometric_dimension_support :
    topologicalKrullDim (geometricFiber P K).left =
      (↑(m - Fintype.card (Set.range (tuple (pointAt P K)))) : WithBot ℕ∞) :=
  (Glued.dimension_reduction _).trans (extended_dimension P K)

theorem scheme_dimension_support :
    topologicalKrullDim ((Glued.pr₂ n m).fiber P) =
      (↑(m - Fintype.card (Set.range (tuple (pointAt P K)))) : WithBot ℕ∞) :=
  (extended_dimension_invariant P K).symm.trans (extended_dimension P K)

end IsoComm.V19.Hilb.Punctual
