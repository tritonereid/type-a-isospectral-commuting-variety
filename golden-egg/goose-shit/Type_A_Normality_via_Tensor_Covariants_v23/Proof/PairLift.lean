import Proof.Pair
import Proof.YCoeff
import Proof.TwoColumn

/-!
# Polynomial substitutions in the pair condition

Upgrade the pointwise condition to a universal arc by coefficient comparison,
then allow polynomial parameters. The shift in the second eigenvalue variable
commutes with extracting polynomial coefficients in those variables.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial
variable {n r : ℕ}

def xVar (i : Fin n) : VarsR n r := .inr (.inl i)
def gVar (a : Fin r) (i : Fin n) : VarsR n r := .inl (a,i)

def pairArc {A : Type*} [CommRing A] (i j : Fin n) (Z : VarsR n r → Polynomial A) :
    VarsR n r → Polynomial A
  | .inl (a,k) => if k = j then Z (gVar a i) + Polynomial.X * Z (gVar a j)
      else Z (gVar a k)
  | .inr (.inl k) => if k = j then Z (xVar i) + Polynomial.X * Z (xVar j)
      else Z (xVar k)
  | .inr (.inr k) => if k = j then Z (yVar i) + Polynomial.X * Z (yVar j)
      else Z (yVar k)

def universalArc (i j : Fin n) : VarsR n r → Polynomial (PolyR n r) :=
  pairArc i j (fun s => Polynomial.C (X s))

theorem eval_universal (i j : Fin n) (P : PolyR n r) (p : VarsR n r → ℂ) :
    Polynomial.map (eval p) (aeval (universalArc i j) P) =
      pairPolynomial i j (Matrix.of fun a k => p (gVar a k)) (fun k => p (xVar k))
        (fun k => p (yVar k)) 1 (p (xVar j)) (p (yVar j)) P := by
  unfold pairPolynomial
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.map_C,
      eval_C, Polynomial.algebraMap_eq]
  | add P Q hP hQ => rw [map_add, Polynomial.map_add, hP, hQ, map_add]
  | mul_X P s hP =>
    rw [map_mul, Polynomial.map_mul, hP, map_mul, aeval_X, aeval_X]
    refine congrArg (HMul.hMul _) ?_
    rcases s with ⟨a,k⟩ | (k|k) <;> by_cases h : k = j <;>
      simp [h, universalArc, pairArc, pairVar]

variable {d : ℕ} {P : PolyR n r} {i j : Fin n}

theorem universal_of_pair
    (h : ∀ g a b c u v, Polynomial.X ^ d ∣ pairPolynomial i j g a b c u v P) :
    Polynomial.X ^ d ∣ aeval (universalArc i j) P := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  apply MvPolynomial.funext
  intro p
  rw [map_zero, ← Polynomial.coeff_map, eval_universal]
  exact Polynomial.X_pow_dvd_iff.mp (h _ _ _ _ _ _) k hk

theorem lift_of_pair
    (h : ∀ g a b c u v, Polynomial.X ^ d ∣ pairPolynomial i j g a b c u v P)
    {A : Type*} [CommRing A] [Algebra ℂ A] (Z : VarsR n r → Polynomial A) :
    Polynomial.X ^ d ∣ aeval (pairArc i j Z) P := by
  let e := aeval (R := ℂ) Z
  let φ := Polynomial.eval₂RingHom e.toRingHom Polynomial.X
  have hX : φ Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _
  have hC (Q : PolyR n r) : φ (Polynomial.C Q) = e Q := Polynomial.eval₂_C _ _
  have he (Q : PolyR n r) : φ (aeval (universalArc i j) Q) =
      aeval (pairArc i j Z) Q := by
    induction Q using MvPolynomial.induction_on with
    | C z =>
      rw [aeval_C, Polynomial.algebraMap_apply, algebraMap_eq, hC, aeval_C, aeval_C]
    | add U V hU hV => rw [map_add, map_add, hU, hV, map_add]
    | mul_X U s hU =>
      rw [map_mul, map_mul, hU, map_mul, aeval_X, aeval_X]
      refine congrArg (HMul.hMul _) ?_
      rcases s with ⟨a,k⟩ | (k|k) <;> by_cases hk : k = j <;>
        simp only [universalArc, pairArc, hk, ↓reduceIte, map_add, map_mul, hX, hC, e, aeval_X]
  have hg := map_dvd φ (universal_of_pair h)
  rwa [map_pow, hX, he] at hg

theorem PairDivisible.universal (h : PairDivisible d P) (hij : i ≠ j) :
    Polynomial.X ^ d ∣ aeval (universalArc i j) P :=
  universal_of_pair (h i j hij)

theorem PairDivisible.lift (h : PairDivisible d P) (hij : i ≠ j)
    {A : Type*} [CommRing A] [Algebra ℂ A] (Z : VarsR n r → Polynomial A) :
    Polynomial.X ^ d ∣ aeval (pairArc i j Z) P :=
  lift_of_pair (h i j hij) Z

end IsoComm.Chart
