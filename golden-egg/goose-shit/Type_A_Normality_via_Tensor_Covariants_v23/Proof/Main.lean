import Proof.StairDescent
import Proof.StairThreeComplete
import Proof.Geometry

/-!
# Theorem 1.1. Normality of the type A isospectral commuting variety

The direct proof uses polarization, path interpolation, and signed
projection on the ordered columns. The last formulation spells out
the geometric assertion on the coordinate rings of the full point sets.
-/

noncomputable section
namespace IsoComm
open Chart.Stair.ModulePath

/-- Theorem 1.1, simultaneously for every positive rank. -/
theorem theorem11 : Theorem11 := theorem11_of_three three_cases

theorem normal_gl (n : ℕ) (hn : 0 < n) : IsIntegrallyClosed (Coord n) :=
  (theorem11 n hn).1

theorem normal_sl (n : ℕ) (hn : 0 < n) : IsIntegrallyClosed (CoordSL n) :=
  (theorem11 n hn).2.1

theorem extension_gl (n : ℕ) (hn : 0 < n) : Extension (@eigA n) (@eigB n) :=
  (theorem11 n hn).2.2.1

theorem extension_sl (n : ℕ) (hn : 0 < n) : Extension (@eigASL n) (@eigBSL n) :=
  (theorem11 n hn).2.2.2

/-- All local rings are integrally closed domains. Restricting regular
functions to the locus without triple collisions is bijective. -/
theorem geometric_theorem11 (n : ℕ) (hn : 0 < n) : GeometricMain n :=
  (geometricMain_iff hn).mpr (theorem11 n hn)

open Points in
theorem theorem11_explicit (n : ℕ) (hn : 0 < n) :
    NormalStalks (PointCoord n) ∧ NormalStalks (SLPointCoord n) ∧
    Extension (coordA (id : Point n → Point n)) (coordB id) ∧
    Extension (coordA (Subtype.val : SLPoint n → Point n)) (coordB Subtype.val) :=
  geometric_theorem11 n hn

end IsoComm

