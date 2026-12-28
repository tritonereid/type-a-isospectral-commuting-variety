import Proof.V24DepthInputIncidence
import Proof.V24DepthInputLocalTensor
import Proof.V24BundleTensor

/-!
# The localized module of the actual pulled-back product

The section equivalence on an ordered chart identifies the pullback with
the scalar extension of a tensor. We prove finite generation and the
localized projective bound for these sections, retaining every auxiliary
finite locally free sheaf.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry V19.Hilb.Affine V19.Hilb.External
open Scheme.Modules Glued TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000

variable (E : Bundle n m) (J : Finset (Fin n))

lemma part_finite (hS : S.Nonempty) :
    Module.Finite (U S) (BundlePart E J S) := by
  have := noetherian_base hS
  have : Module.Finite (A S) (BaseTensor S J) := Module.Finite.equiv (baseTensor hS J).symm
  infer_instance

variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (Q : Ideal (U S)) [Q.IsPrime] (hq : underPoint Q ∈ s.locus)

include hq in
theorem part_bound (hS : S.Nonempty) :
    HasProjectiveDimensionLE
      (localized Q (ModuleCat.of (U S) (BundlePart E J S))) (J ∩ s.swap.hits).card :=
  pull_tensor_bound Q (E.obj S) (ModuleCat.of (A S) (BaseTensor S J))
    (idealProduct S J) (pullTensor hS J) (ordered_product_bound Q s hq hS J)

variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]

abbrev sections (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (J : Finset (Fin n)) (hS : S.Nonempty) : ModuleCat.{0} (U S) :=
  Sec (orderedMap S hS) (Bundles.orderedTensor M J)

lemma sections_finite (hS : S.Nonempty) :
    Module.Finite (U S) (sections M J hS) := by
  have := part_finite (bundle M) J hS
  exact Module.Finite.equiv (Bundles.read M J hS)

include hq in
theorem sections_bound (hS : S.Nonempty) :
    HasProjectiveDimensionLE (localized Q (sections M J hS)) (J ∩ s.swap.hits).card :=
  equivalent_bound (local_equiv Q
    (M:=ModuleCat.of (U S) (BundlePart (bundle M) J S)) (N:=sections M J hS)
      (Bundles.read M J hS)) (part_bound (bundle M) J s Q hq hS)

include hq in
theorem sections_resolution (hS : S.Nonempty) :
    FreeResolution (Localization.AtPrime Q) (localized Q (sections M J hS))
      (J ∩ s.swap.hits).card := by
  have := noetherian_ordered S
  have := sections_finite J M hS
  exact finite_free_of_bound _ (sections_bound J s Q hq M hS)

end IsoComm.V23.DepthInput
