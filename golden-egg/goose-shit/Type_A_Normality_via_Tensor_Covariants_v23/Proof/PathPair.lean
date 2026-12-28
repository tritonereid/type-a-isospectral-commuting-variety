import Proof.Antisym
import Proof.StairPoly

/-!
# Transporting the pair condition by column and row maps
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial

variable {n m N M d : ℕ}

def inclVar (p : Fin n → Fin N) (t : Fin m → Fin M) : VarsR n m → VarsR N M
  | .inl (a,i) => gVar (t a) (p i)
  | .inr (.inl i) => xVar (p i)
  | .inr (.inr i) => yVar (p i)

lemma pair_incl (p : Fin n → Fin N) (t : Fin m → Fin M) (hp : Function.Injective p)
    (i j : Fin n) (g : Matrix (Fin M) (Fin N) ℂ) (a b : Fin N → ℂ) (c u v : ℂ)
    (P : PolyR n m) :
    pairPolynomial (p i) (p j) g a b c u v (rename (inclVar p t) P) =
      pairPolynomial i j (g.submatrix t p) (a ∘ p) (b ∘ p) c u v P := by
  rw [pairPolynomial,pairPolynomial,aeval_rename]
  refine congrArg (fun Z => aeval Z P) ?_
  funext s
  rcases s with ⟨r,k⟩|k|k <;>
    simp only [Function.comp_apply,inclVar,pairVar,hp.eq_iff,gVar,xVar,yVar,Matrix.submatrix_apply]

lemma pair_perm {P : PolyR n m} (h : PairDivisible d P) (τ : Equiv.Perm (Fin n)) :
    PairDivisible d (permuteCols τ P) := by
  intro i j hij g a b c u v
  obtain ⟨i,rfl⟩ := τ.surjective i
  obtain ⟨j,rfl⟩ := τ.surjective j
  change Polynomial.X ^ d ∣ pairPolynomial (τ i) (τ j) g a b c u v
    (rename (inclVar τ id) P)
  rw [pair_incl _ _ τ.injective]
  exact h i j (fun he => hij (congrArg τ he)) _ _ _ _ _ _

end IsoComm.Chart.Stair.ModulePath
