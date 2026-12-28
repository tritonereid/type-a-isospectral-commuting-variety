import Proof.Coloring
import Proof.RowSpan
import Proof.PairArc

/-!
# Polynomial interpolation on the colourings of a permutation

For an ordered configuration of n points of the plane, each input is assigned
one of these points. A single polynomial in the original coordinates and
the m assigned points should represent the given family on all proper
colourings. The order of the variables below is x then y in each block.
-/

noncomputable section
namespace IsoComm.Coloring
open MvPolynomial Equiv Chart.Row

variable {n m : ℕ}

abbrev TestPoly (n m : ℕ) := MvPolynomial ((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)) ℂ
abbrev Family (n m : ℕ) := (Fin m → Fin n) → Coeff n

def pull (f : Fin m → Fin n) : TestPoly n m →ₐ[ℂ] Coeff n :=
  rename (Sum.elim id (Sum.map f f))

def Polygraph (β : Perm (Fin m)) (F : Family n m) : Prop :=
  ∃ H : TestPoly n m, ∀ f, Proper β f → F f = pull f H

def rayVar (i j : Fin n) (a b : Fin n → ℂ) (u v : ℂ) :
    Fin n ⊕ Fin n → Polynomial ℂ
  | .inl k => if k = j then Polynomial.C (a i) + Polynomial.X * Polynomial.C u
      else Polynomial.C (a k)
  | .inr k => if k = j then Polynomial.C (b i) + Polynomial.X * Polynomial.C v
      else Polynomial.C (b k)

def probe (i j : Fin n) (a b : Fin n → ℂ) (u v : ℂ) :
    Coeff n →ₐ[ℂ] Polynomial ℂ := aeval (rayVar i j a b u v)

def bit (i j : Fin n) (c : Bool) : Fin n := if c then j else i

end IsoComm.Coloring
