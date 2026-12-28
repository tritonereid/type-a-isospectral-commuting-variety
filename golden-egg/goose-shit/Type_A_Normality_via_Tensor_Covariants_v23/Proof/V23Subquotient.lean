import Proof.V23Stable
import Proof.V23FixedClass

/-! # Nonzero invariant classes in a stable subquotient -/

noncomputable section
namespace IsoComm.V23
open scoped Classical
open Coloring V19 V19.Cx
set_option backward.isDefEq.respectTransparency false
variable {n m : ℕ} {P : Ideal (TestPoly n m)} [P.IsPrime] {d : ℕ}

abbrev Pair (P : Ideal (TestPoly n m)) [P.IsPrime] (d : ℕ) :=
  StablePair (A := Loc P) (V := stalkTerm P d) (stalkS P d)

/-- Definition 4.9. Both submodules are stable under every individual
polynomial in the j-th input, as well as all input permutations. -/
def PolynomialStable (W : Pair P d) : Prop :=
  Stable P d W.upper ∧ Stable P d W.lower

theorem fixed (W : Pair P d) (hd : (PrimeStratum P).rank = d)
    (hw : PolynomialStable W) [Nontrivial W.quotient] : W.fixedClass := by
  have hd' : Detects P (stalkS P d) (stalkQ P d) := by
    rw [← hd]
    exact stalk_detects P
  exact W.fixed (hd' _ _ W.strict
    ((stable_iff P d W.upper).mp hw.1) ((stable_iff P d W.lower).mp hw.2))

/-- Lemma 4.10. Degree r is written as a+1 so its incoming differential
is indexed by a. The fixed vector is an element of the quotient itself. -/
theorem lemma410 (P : Ideal (TestPoly n m)) [P.IsPrime]
    (a : ℕ) (ha : (PrimeStratum P).rank = a+1) :
    (∀ d, (PrimeStratum P).rank < d → Subsingleton (stalkTerm P d)) ∧
    Function.Exact ((covCube n m).delta P.primeCompl a)
      ((covCube n m).delta P.primeCompl (a+1)) ∧
    ∀ W : Pair P (a+1), PolynomialStable W → Nontrivial W.quotient → W.fixedClass :=
  ⟨(Cx.lemma44 P a ha).1,(Cx.lemma44 P a ha).2.1,fun W hw _ => fixed W ha hw⟩

end IsoComm.V23
