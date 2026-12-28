import Proof.V24DirectNormal
import Proof.V24HartogsMain

/-! # Theorem 5.2 using the extension from U₁ for every positive tensor order -/

noncomputable section
namespace IsoComm.V23.DirectProof
open V19 MvPolynomial Points AlgebraicGeometry CategoryTheory
open scoped Classical IsoComm.V23.Triples
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000
attribute [local instance] V19.normAlg V19.normMod Triples.ynMod Triples.ygMod

theorem normalization (n : ℕ) : Function.Bijective (pull n) := by
  suffices Function.Bijective (algebraMap (Coord n) (Norm n)) from
    this.comp (coordinate n).bijective
  constructor
  · intro x y h
    exact IsFractionRing.injective (Coord n) (Rat n) (congrArg Subtype.val h)
  · intro x
    obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (Rat n)).mp (normal n)
      (show IsIntegral (Coord n) x.val from x.property)
    exact ⟨a,Subtype.ext ha⟩

theorem flat (n : ℕ) : Module.Flat (Y n) (glRing n) :=
  have := Depth.flat_norm n
  Module.Flat.of_linearEquiv (LinearEquiv.ofBijective (Triples.linearPull n) (normalization n))

theorem height_one (n : ℕ) (p : PrimeSpectrum (glRing n)) (hp : p.asIdeal.height < 2) :
    p ∈ noTripleOpen (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  rw [mem_noTripleOpen]
  by_contra h
  have := flat n
  apply hp.not_ge
  apply Triples.codimension (eig1 (glCoordinates n)) p.asIdeal
  rw [Triples.family]
  exact h

theorem closed (n : ℕ) : IsIntegrallyClosed (glRing n) := by
  have := normal n
  exact IsIntegrallyClosed.of_equiv (coordinate n).symm.toRingEquiv

/-- Both image closures are normal. Regular functions on the no-triple
locus of the general linear variety extend uniquely. -/
theorem theorem52 (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
      Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) := by
  have := closed n
  have h := normalStalks_iff.mpr (closed n)
  exact ⟨h, Scalars.normal_down hn h, Hartogs.affine _ (height_one n)⟩

end IsoComm.V23.DirectProof
