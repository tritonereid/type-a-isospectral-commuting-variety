import Proof.PairLift

/-!
# Layers adapted to a single collision

Outside a fixed pair of columns a layer consists of arbitrary single entries.
On the pair use a minor, or the product of two entries times a coordinate
difference. After inverting differences outside this pair all three types
can be represented by decorated determinants.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart

variable {n r : ℕ}

def AtPair (i j : Fin n) (d : ℕ) (P : PolyR n r) : Prop :=
  ∀ g a b c u v, Polynomial.X ^ d ∣ pairPolynomial i j g a b c u v P

def exterior (i j : Fin n) := Finset.univ.filter fun k => k ≠ i ∧ k ≠ j

def exteriorMon (i j : Fin n) (w : Fin n → Fin r) : PolyR n r :=
  ∏ k ∈ exterior i j, X (gVar (w k) k)

def core (i j : Fin n) (u v : Fin r) : Option Bool → PolyR n r
  | none => X (gVar u i) * X (gVar v j) - X (gVar v i) * X (gVar u j)
  | some true => X (gVar u i) * X (gVar v j) * (X (xVar j) - X (xVar i))
  | some false => X (gVar u i) * X (gVar v j) * (X (yVar j) - X (yVar i))

def layer (i j : Fin n) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) : PolyR n r :=
  exteriorMon i j w * core i j u v t

inductive PairSpan (i j : Fin n) : ℕ → PolyR n r → Prop
  | base {P : PolyR n r} : Generated 0 P → PairSpan i j 0 P
  | layer (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) :
    PairSpan i j 1 (Chart.layer i j w u v t)
  | zero (d : ℕ) : PairSpan i j d 0
  | mul {d e : ℕ} {P Q : PolyR n r} :
    PairSpan i j d P → PairSpan i j e Q → PairSpan i j (d+e) (P*Q)
  | add {d : ℕ} {P Q : PolyR n r} :
    PairSpan i j d P → PairSpan i j d Q → PairSpan i j d (P+Q)

end IsoComm.Chart
