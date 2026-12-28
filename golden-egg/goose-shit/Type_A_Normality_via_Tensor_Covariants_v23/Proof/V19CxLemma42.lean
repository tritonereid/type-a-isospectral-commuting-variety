import Proof.V19CxInv
import Proof.V19SymmExact

/-!
# Lemma 4.2 for the complex of covariants

The input invariants in cohomological degree a+1 vanish at every
prime whose half-codimension is at most a+2.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

theorem lemma42_cov (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ)
    (ha : (PrimeStratum P).rank ≤ a + 2) :
    Subsingleton (fixedH P.primeCompl a) :=
  (fixedH_vanish_iff P.primeCompl a).mpr (Symm.lemma42_poly P a ha)

theorem lemma42_cov_explicit (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ)
    (ha : (PrimeStratum P).rank ≤ a + 2) (x : (covCube n m).H P.primeCompl a)
    (hx : ∀ τ, (permute n τ).onH P.primeCompl a x = x) : x = 0 :=
  congrArg Subtype.val ((lemma42_cov P a ha).elim ⟨x,hx⟩ 0)

end IsoComm.V19.Cx
