import Proof.V19CovCycleGlobal
import Proof.V19CovQuotDescent
import Mathlib.RingTheory.Invariant.Basic

/-!
# The quotient by permutations on arbitrary scheme points
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Cx Coloring
open scoped Classical Pointwise
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {n m : ℕ}

local instance actPoly : MulSemiringAction (Orderings m) (R n m) where
  smul σ p := qPoly σ p
  one_smul := q_id
  mul_smul := qPoly_mul
  smul_zero σ := map_zero (qPoly σ)
  smul_add σ := map_add (qPoly σ)
  smul_one σ := map_one (qPoly σ)
  smul_mul σ := map_mul (qPoly σ)

local instance isInv : Algebra.IsInvariant (B n m) (R n m) (Orderings m) :=
  ⟨fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

local instance commutePoly : SMulCommClass (Orderings m) (B n m) (R n m) where
  smul_comm σ p x := by
    change qPoly σ (p.val * x) = p.val * qPoly σ x
    rw [map_mul,p.property σ]

abbrev action (n : ℕ) (σ : Orderings m) :
    Spec (.of (R n m)) ⟶ Spec (.of (R n m)) :=
  Spec.map (CommRingCat.ofHom (qPoly σ).toRingHom)

@[reassoc] lemma action_quotient (n : ℕ) (σ : Orderings m) :
    action n σ ≫ Glued.quotient n m = Glued.quotient n m := by
  rw [action,Glued.quotient,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => r.property σ))

lemma integralInclusion (n m : ℕ) : (algebraMap (B n m) (R n m)).IsIntegral :=
  (Algebra.IsInvariant.isIntegral (B n m) (R n m) (Orderings m)).1

instance quotient_surjective (n m : ℕ) : Surjective (Glued.quotient n m) :=
  ⟨(integralInclusion n m).comap_surjective Subtype.val_injective⟩

lemma quotient_closed (n m : ℕ) : IsClosedMap (Glued.quotient n m) :=
  PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (integralInclusion n m)

theorem quotient_orbit (p q : PrimeSpectrum (R n m))
    (h : Glued.quotient n m p = Glued.quotient n m q) :
    ∃ σ : Orderings m, action n σ p = q := by
  have e : p.asIdeal.under (B n m) = q.asIdeal.under (B n m) :=
    congrArg PrimeSpectrum.asIdeal h
  obtain ⟨σ,hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (B n m) (R n m) (Orderings m) p.asIdeal q.asIdeal e
  refine ⟨σ⁻¹,PrimeSpectrum.ext ?_⟩
  ext x
  change qPoly σ⁻¹ x ∈ p.asIdeal ↔ x ∈ q.asIdeal
  rw [hσ,Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end IsoComm.V19.Hilb.Symmetric
