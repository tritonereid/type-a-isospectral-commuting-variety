import Proof.V24FiberBoundCover
import Proof.V24FiberBoundCech
import Proof.V24PunctualInvariant
import Proof.V23LocalSupportDegrees

/-!
# The fiber-dimension bound on higher direct images

For the ordered projection, every quasi-coherent module has vanishing
higher direct image stalks in degrees strictly above the fiber dimension.
This is the instance of Stacks Project Tag 02V7 used in the paper. We
prove it directly with finite affine covers and the derived pushforward,
including after extension of the field used to measure the fiber.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open V19.Cx V19.Hilb V19.Hilb.Glued
variable {n m : ℕ}

variable (p : PrimeSpectrum (R n m)) (M : (Glued.ordered n m).Modules) [M.IsQuasicoherent]

lemma above_partition (a : ℕ) (ha : (PrimeStratum p.asIdeal).pfiber < a) :
    IsZero (stalkH (pr₂ n m) p M a) := by
  obtain ⟨b,hb,V,hc,hf⟩ := short_cover p (dimension_fiber p).le
  exact stalk_bound (pr₂ n m) (uAtlas n m).opens (injectiveResolution M) p
    (uAtlas n m).covering (uAtlas n m).affine_faces b hb V hc hf a ha

theorem above_fiber (a : ℕ)
    (ha : topologicalKrullDim ((pr₂ n m).fiber p) < (a : WithBot ℕ∞)) :
    IsZero (stalkH (pr₂ n m) p M a) := by
  rw [dimension_fiber, Nat.cast_lt] at ha
  exact above_partition p M a ha

/-- The traditional degree-a right derived functor computed with injective resolutions. -/
abbrev higher (n m a : ℕ) :=
  (Scheme.Modules.pushforward (pr₂ n m)).rightDerived a

theorem higher_zero (a : ℕ)
    (ha : topologicalKrullDim ((pr₂ n m).fiber p) < (a : WithBot ℕ∞)) :
    IsZero ((Support.linearStalk (X:=Spec (.of (R n m))) p).obj ((higher n m a).obj M)) :=
  (above_fiber p M a ha).of_iso
    ((Support.linearStalk (X:=Spec (.of (R n m))) p).mapIso
      (Support.onSingleCohomology (Scheme.Modules.pushforward (pr₂ n m)) M a)).symm

open V19.Hilb.Punctual
variable (L : Type) [Field L] [Algebra p.asIdeal.ResidueField L]

/-- Any field extension of the residue field may be used to test the dimension. -/
theorem geometric_bound (a : ℕ)
    (ha : topologicalKrullDim (extendedFiber p L) < (a : WithBot ℕ∞)) :
    IsZero ((Support.linearStalk (X:=Spec (.of (R n m))) p).obj ((higher n m a).obj M)) := by
  rw [extended_dimension_invariant] at ha
  exact higher_zero p M a ha

/-- The equivalent bound for the reduced geometric fiber of formula (4). -/
theorem reduced_bound (a : ℕ)
    (ha : topologicalKrullDim (geometricFiber p L).left < (a : WithBot ℕ∞)) :
    IsZero ((Support.linearStalk (X:=Spec (.of (R n m))) p).obj ((higher n m a).obj M)) := by
  rw [geometric_dimension_prime] at ha
  exact higher_zero p M a (by rw [dimension_fiber]; exact ha)

end IsoComm.V23.FiberBound
