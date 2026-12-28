import Proof.V24HartogsAffine
import Proof.V24TripleHartogs

/-!
# The final Hartogs step in Theorem 5.2

The triple-coincidence estimate gives the codimension bound on the complement.
Normality comes from the geometric transform and its identification with the
coordinate ring. We apply the height-one intersection theorem directly.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite Points

/-- Integral closedness of the actual reduced closure of the ordered locus. -/
theorem gl_closed (n : ℕ) : IsIntegrallyClosed (glRing n) := by
  have := FiberBound.normal_via_geometric n
  exact IsIntegrallyClosed.of_equiv (coordinate n).symm.toRingEquiv

/-- Every point of codimension at most one lies in the no-triple open. -/
lemma gl_low (n : ℕ) (p : PrimeSpectrum (glRing n)) (hp : p.asIdeal.height < 2) :
    p ∈ noTripleOpen (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  rw [mem_noTripleOpen]
  by_contra h
  exact hp.not_ge (Triples.triple_height n p.asIdeal h)

/-- Rational functions regular on the no-triple open extend uniquely to
the coordinate ring of the closure. -/
theorem gl_fractions (n : ℕ) {K : Type*} [Field K] [Algebra (glRing n) K]
    [IsFractionRing (glRing n) K] {f : K}
    (hf : RegularOn (noTriple (eig1 (glCoordinates n)) (eig2 (glCoordinates n))) f) :
    ∃! r : glRing n, algebraMap (glRing n) K r = f := by
  have := gl_closed n
  apply extend_fraction _ hf
  intro P hP he
  apply gl_low n ⟨P, hP⟩
  change P.height < 2
  rw [he]
  exact_mod_cast (show (1 : ℕ) < 2 by decide)

/-- Extension on the no-triple open via normality and codimension. -/
theorem gl_extension (n : ℕ) :
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  have := gl_closed n
  exact affine _ (gl_low n)

/-- The normality and restriction conclusions, using the normal Hartogs step. -/
theorem theorem52 (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  have h := normalStalks_iff.mpr (gl_closed n)
  exact ⟨h, Scalars.normal_down hn h, gl_extension n⟩

end IsoComm.V23.Hartogs
