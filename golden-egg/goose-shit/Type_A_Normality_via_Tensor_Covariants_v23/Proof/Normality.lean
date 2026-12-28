import Proof.V24HartogsSLMain

/-!
# Theorem 5.2 of paper v23

The two rings are the polynomial coordinate rings modulo the vanishing
ideals of the Zariski closures of the two ordered diagonal images.
The trace-zero parametrization imposes both trace conditions.

The proof uses the comparison extended from the first open through the
diagonal filtration. Vanishing in the top degree gives surjectivity of the
last differential. The tensor recursion and the entry spanning theorem
then give equality with the normalization. Splitting off the two scalar
coordinates gives the trace-zero result.
-/

noncomputable section
namespace IsoComm.V23.Main
open Points

/-- Normality means that every local ring is an integrally closed domain.
The sole rank hypothesis is positivity. -/
theorem normality (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) := by
  have h : NormalStalks (glRing n) := normalStalks_iff.mpr (DirectProof.closed n)
  exact ⟨h, Scalars.normal_down hn h⟩

/-- The coordinate-ring form, including the domain assertions. -/
theorem rings (n : ℕ) (hn : 0 < n) :
    (IsDomain (glRing n) ∧ IsIntegrallyClosed (glRing n)) ∧
    (IsDomain (slRing n) ∧ IsIntegrallyClosed (slRing n)) := by
  have h := normality n hn
  have := Scalars.sl_domain hn
  exact ⟨⟨inferInstance, normalStalks_iff.mp h.1⟩, ⟨inferInstance, normalStalks_iff.mp h.2⟩⟩

/-- Both normality statements and unique extension from the open where
no three ordered joint eigenvalues coincide. -/
theorem theorem52 (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) ∧
    Extension (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) := by
  obtain ⟨hg, hs⟩ := normality n hn
  exact ⟨hg, hs, (DirectProof.theorem52 n hn).2.2, Hartogs.sl_extension n hn⟩

end IsoComm.V23.Main
