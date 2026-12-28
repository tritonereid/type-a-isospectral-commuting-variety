import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Adjoin.Basic

noncomputable section
open Matrix
namespace IsoComm

abbrev Param (n : ℕ) := GL (Fin n) ℂ × (Fin n → ℂ) × (Fin n → ℂ)

variable {n : ℕ}

def x (p : Param n) := p.1.val * Matrix.diagonal p.2.1 * (p.1⁻¹).val
def y (p : Param n) := p.1.val * Matrix.diagonal p.2.2 * (p.1⁻¹).val

def generators (n : ℕ) : Set (Param n → ℂ) :=
  { f | (∃ i j, f = fun p => x p i j) ∨ (∃ i j, f = fun p => y p i j) ∨
    (∃ i, f = fun p => p.2.1 i) ∨ (∃ i, f = fun p => p.2.2 i) }

def Coord (n : ℕ) : Subalgebra ℂ (Param n → ℂ) :=
  Algebra.adjoin ℂ (generators n)

end IsoComm
