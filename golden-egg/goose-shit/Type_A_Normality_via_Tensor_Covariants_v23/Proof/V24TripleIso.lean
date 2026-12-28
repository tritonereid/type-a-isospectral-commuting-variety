import Proof.V24FiberBoundLast
import Proof.V24TripleBase
import Proof.V24Input913

/-! # Flatness over the ordered second coordinates, before and after normality -/

noncomputable section
namespace IsoComm.V23.Triples
open V19 MvPolynomial Points
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

attribute [local instance] V19.normAlg V19.normMod

attribute [local instance] ynMod ygMod

lemma normalization_map (n : ℕ) : Function.Bijective (algebraMap (Coord n) (Norm n)) := by
  constructor
  · intro x y h
    exact IsFractionRing.injective (Coord n) (Rat n) (congrArg Subtype.val h)
  · intro x
    have hn := FiberBound.normal_via_geometric n
    obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (Rat n)).mp hn
      (show IsIntegral (Coord n) x.val from x.property)
    exact ⟨a,Subtype.ext ha⟩

theorem pull_bijective (n : ℕ) : Function.Bijective (pull n) :=
  (normalization_map n).comp (coordinate n).bijective

def normalizationIso (n : ℕ) : glRing n ≃ₐ[ℂ] Norm n :=
  AlgEquiv.ofBijective (pull n) (pull_bijective n)

theorem flat (n : ℕ) : Module.Flat (Y n) (glRing n) :=
  have := Depth.flat_norm n
  Module.Flat.of_linearEquiv (LinearEquiv.ofBijective (linearPull n) (pull_bijective n))

end IsoComm.V23.Triples
