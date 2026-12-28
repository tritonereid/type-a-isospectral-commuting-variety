import Proof.V24DepthInputLocalTensor
import Proof.V23LocalSupportMain
import Proof.V19DepthModPull

/-!
# From module depth to actual sheaf cohomology with support

For a quasi-coherent module on an affine scheme the comparison is made
at the module-valued stalk, using the canonical isomorphism of its local
ring with the localization. Vanishing concerns the actual right derived
functor of sections with support in the category of sheaves of modules.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits V19.Hilb.Affine
open Scheme.Modules
open scoped IsoComm.V23.Affine Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 110000
variable {A : CommRingCat.{0}} (p : PrimeSpectrum A)
  (M : (Spec A).Modules) [M.IsQuasicoherent]

def stalk_iso :
    localized p.asIdeal (sect M) ≅ (Support.point p).obj M :=
  (IsoComm.V23.Affine.localized p (sect M)).toModuleIso ≪≫
    (Support.point p).mapIso (asIso M.fromTildeΓ)

lemma stalk_depth (J : Ideal A) :
    (atPoint p.asIdeal J).depth ((Support.point p).obj M) =
      (atPoint p.asIdeal J).depth (localized p.asIdeal (sect M)) :=
  Ideal.depth_eq_of_iso _ (stalk_iso p M).symm

lemma stalk_bound {d : ℕ} (h : HasProjectiveDimensionLE (localized p.asIdeal (sect M)) d) :
    HasProjectiveDimensionLE ((Support.point p).obj M) d :=
  equivalent_bound (stalk_iso p M).toLinearEquiv h

variable [IsNoetherianRing A]

lemma local_support [Module.Finite A (sect M)] (J : Ideal A) (hJ : J ≤ p.asIdeal)
    (r : ℕ) (hd : (r : ℕ∞) ≤ (atPoint p.asIdeal J).depth (localized p.asIdeal (sect M)))
    (a : ℕ) (ha : a < r) :
    IsZero ((Support.point p).obj (((Support.supported (Support.apart J)).rightDerived a).obj M)) := by
  have e := (Support.point p).mapIso
    (((Support.supported (Support.apart J)).rightDerived a).mapIso (asIso M.fromTildeΓ))
  have h : IsZero (((Support.torsion (atPoint p.asIdeal J)).rightDerived a).obj
      (localized p.asIdeal (sect M))) :=
    (Support.criterion_derived _ (proper_at p.asIdeal hJ) _ (r : ℤ)).mp
      (by simpa using hd) a (by omega)
  exact (h.of_iso (Support.stalkComparison J p (sect M) a)).of_iso e.symm

end IsoComm.V23.DepthInput
