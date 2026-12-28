import Proof.V24HartogsSLCoordinates
import Proof.V24HartogsSLFlat
import Proof.V24HartogsScheme

/-!
# Triple coincidences and their codimension under the scalar projection

The trace-zero triple locus pulls back to the triple locus with two free
scalar coordinates. Every prime of the base has a lift of equal height
because the projection is faithfully flat. Thus the exclusion of primes
of height at most one descends to the trace-zero space.
-/

noncomputable section
namespace IsoComm.V23.Hartogs
open AlgebraicGeometry TopologicalSpace CategoryTheory
open Points Density
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} (hn : 0 < n)

abbrev slSpec (n : ℕ) := Spec (CommRingCat.of (slRing n))

abbrev slOpen (n : ℕ) : (slSpec n).Opens :=
  noTripleOpen (eig1 (slCoordinates n)) (eig2 (slCoordinates n))

/-- The morphism removing the two mean eigenvalues. -/
def scalarProjection (hn : 0 < n) : Spec (CommRingCat.of (glRing n)) ⟶ slSpec n :=
  Spec.map (CommRingCat.ofHom (Scalars.projection hn))

theorem noTriple_comap (q : Ideal (glRing n)) :
    noTriple (eig1 (slCoordinates n)) (eig2 (slCoordinates n))
      (q.comap (Scalars.projection hn)) ↔
    noTriple (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) q := by
  simp only [noTriple, Ideal.mem_comap, projection_first, projection_second]

theorem scalarProjection_preimage :
    scalarProjection hn ⁻¹ᵁ slOpen n =
      noTripleOpen (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  ext q
  exact noTriple_comap hn q.asIdeal

/-- Lift any trace-zero prime to one of exactly the same height. -/
theorem sl_height_lift (p : Ideal (slRing n)) [p.IsPrime] :
    ∃ q : Ideal (glRing n), q.IsPrime ∧ q.comap (Scalars.projection hn) = p ∧
      q.height = p.height := by
  let := Scalars.overSL hn
  have := Scalars.faithfullyFlat hn
  exact lift_height (glRing n) p

include hn in
theorem sl_height_of_gl
    (hgl : ∀ q : PrimeSpectrum (glRing n), q.asIdeal.height < 2 →
      q ∈ noTripleOpen (eig1 (glCoordinates n)) (eig2 (glCoordinates n)))
    (p : PrimeSpectrum (slRing n)) (hp : p.asIdeal.height < 2) : p ∈ slOpen n := by
  obtain ⟨q, hq, hq', hheight⟩ := sl_height_lift hn p.asIdeal
  have h := hgl ⟨q, hq⟩ (hheight.trans_lt hp)
  change noTriple (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) p.asIdeal
  rw [← hq', noTriple_comap]
  exact h

end IsoComm.V23.Hartogs
