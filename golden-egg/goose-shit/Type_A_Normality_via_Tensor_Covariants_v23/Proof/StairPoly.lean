import Proof.Stair
import Proof.Walk

/-!
# Expansions of polarized polynomials over the second coordinates
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial

abbrev Idx (n m : ℕ) := (Fin n → ℕ) × (Fin m → Fin n)

variable {n m : ℕ}

def poly (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ) : PolyR n m :=
  ∑ z ∈ S, rename yVar (F z) * mon z.2 z.1

end IsoComm.Chart.Stair
