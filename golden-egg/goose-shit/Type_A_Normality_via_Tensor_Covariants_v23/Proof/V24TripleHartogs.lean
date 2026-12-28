import Proof.V24Codimension
import Proof.V24TripleIso
import Proof.V24ScalarFlat

/-! # Triple coincidences and the last two steps of Theorem 5.2 -/

noncomputable section
namespace IsoComm.V23.Triples
open V19 MvPolynomial Points
open scoped Classical
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}
attribute [local instance] ygMod

lemma first_injective (n : ℕ) : Function.Injective (eig1 (glCoordinates n)) := by
  intro i j h
  exact eigA_injective n (by simpa only [firstCoordinate] using congrArg (coordinate n) h)

lemma family (n : ℕ) :
    (fun i => algebraMap (Y n) (glRing n) (X i)) = eig2 (glCoordinates n) :=
  funext second_X

/-- Every prime in the complement of the no-triple open has height at least two. -/
theorem triple_height (n : ℕ) (P : Ideal (glRing n)) [P.IsPrime]
    (h : ¬ noTriple (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) P) :
    2 ≤ P.height := by
  have := flat n
  apply codimension (eig1 (glCoordinates n)) P
  rw [family]
  exact h

theorem hartogs_gl (n : ℕ) :
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  have := flat n
  apply extension_of_fractions _ _ (first_injective n)
  intro f hf
  refine (IsoComm.hartogs ℂ (eig1 (glCoordinates n)) (f:=f) ?_).exists
  rw [family]
  exact hf

/-- A second proof via vanishing on the actual geometric transform, the faithfully
flat trace projection and the Hartogs argument with two transverse differences. -/
theorem normality (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  have := FiberBound.normal_via_geometric n
  have h := normalStalks_iff.mpr (IsIntegrallyClosed.of_equiv (coordinate n).symm.toRingEquiv)
  exact ⟨h,Scalars.normal_down hn h,hartogs_gl n⟩

end IsoComm.V23.Triples
