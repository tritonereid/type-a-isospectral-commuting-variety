import Proof.V19CovAverage
import Proof.V19PolygraphSupport
import Proof.V19CovFlat

/-!
# Tensor covariants, §§1.2–1.4

The matrix model of the Hom space is `Diag.TensorCov`, with the group acting
on the integral closure of the coordinate ring. The symmetric source is the
quotient of the tensor power by input permutation relations. `SymSource`
keeps the corresponding linear maps as matrices with invariant columns.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Polygraph Evaluation
variable {n m : ℕ}
attribute [local instance] IsoComm.V19.normAlg IsoComm.V19.normMod

/-- The linear identification over the ordered eigenvalue polynomial ring. -/
def symEquiv (n m : ℕ) : symCov n m ≃ₗ[Coeff n] poly n m :=
  generated.symEquiv (cov_generated n m)

lemma symEquiv_apply (F : symCov n m) (r : Word n m) :
    (symEquiv n m F).val r = ∑ s, F.val r s := rfl

/-- The same identification with the literal vanishing-ideal quotient. -/
def symmetricPolygraph (n m : ℕ) :
    SymSource n m ≃ₗ[ℂ] Polygraph.Coordinate n m :=
  generated.symmetricCoordinate (cov_generated n m)

lemma symmetricPolygraph_apply (T : SymSource n m) (r : Word n m) :
    (coordinateLin n m (symmetricPolygraph n m T)).val r =
      ∑ s, diag n m T.val r s :=
  generated.coordinate_apply (cov_generated n m) _ _

theorem symmetricPolygraph_inverse (H : Fin m → Plane) (v : Fin n → Norm n)
    (r : Word n m) :
    onPure ((symmetricPolygraph n m).symm (Ideal.Quotient.mk _ (slots n H))).val.val v r =
      ∏ i, (xy n (H i)).mulVec v (r i) :=
  inverse_formula (cov_generated n m) H v r

/-- Proposition 1.4. The support equality is scheme-theoretic at the level
of annihilator ideals, and in particular gives equality of the underlying
closed subsets of the affine spectrum. -/
theorem proposition14 (n m : ℕ) :
    Nonempty (SymSource n m ≃ₗ[ℂ] Polygraph.Coordinate n m) ∧
    Nonempty (symCov n m ≃ₗ[Coeff n] poly n m) ∧
    Nonempty (TensorCov n m ≃ₗ[ℂ] cov n m) ∧
    Module.Finite (Coeff n) (cov n m) ∧
    Module.annihilator (TestPoly n m) (cov n m) = ideal n m ∧
    Module.support (TestPoly n m) (cov n m) = PrimeSpectrum.zeroLocus (ideal n m) :=
  ⟨⟨symmetricPolygraph n m⟩,⟨symEquiv n m⟩,⟨tensorEquiv n m⟩,
    covFinite n m,Polygraph.annihilator n m,Polygraph.support n m⟩

end IsoComm.V19
