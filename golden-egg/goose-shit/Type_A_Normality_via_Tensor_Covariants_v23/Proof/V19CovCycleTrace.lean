import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Local multiplicities as traces of idempotents

A finite-dimensional algebra is the product of its local factors. The
trace of multiplication by the corresponding projector is the vector-space
dimension of that factor, equal to its length over an algebraically closed
ground field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Module
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k]

lemma local_length (k : Type*) [Field k] [IsAlgClosed k] (L : Type*) [CommRing L]
    [IsLocalRing L] [Algebra k L] [Module.Finite k L] :
    Module.length L L = (finrank k L : ℕ∞) := by
  have : Module.Finite k (IsLocalRing.ResidueField L) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k L (IsLocalRing.ResidueField L)).toLinearMap
      IsLocalRing.residue_surjective
  have he : finrank k (IsLocalRing.ResidueField L) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  have h := IsLocalRing.length_restrictScalars k L L
  rw [← Module.length_eq_of_surjective (M:=IsLocalRing.ResidueField L)
      (IsLocalRing.residue_surjective (R:=k)),Module.length_eq_finrank,Module.length_eq_finrank,
      he,Nat.cast_one,mul_one] at h
  exact h.symm

variable {E : Type*} [CommRing E] [Algebra k E] [Module.Finite k E]
variable (p : PrimeSpectrum E)

abbrev loc (p : PrimeSpectrum E) := Localization.AtPrime p.asIdeal

lemma loc_finite (k : Type*) [Field k] [Algebra k E] [Module.Finite k E] (p : PrimeSpectrum E) :
    Module.Finite k (loc p) := by
  have : IsArtinianRing E := .of_finite k _
  exact Module.Finite.of_surjective (IsScalarTower.toAlgHom k E (loc p)).toLinearMap
    (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (loc p))

section Discrete
variable [DiscreteTopology (PrimeSpectrum E)]

def projector (p : PrimeSpectrum E) : E :=
  (PrimeSpectrum.toPiLocalizationEquiv E).symm (Pi.single p 1)

lemma projector_eq (q : PrimeSpectrum E) :
    algebraMap E (loc q) (projector p) = if q = p then 1 else 0 := by
  change PrimeSpectrum.toPiLocalizationEquiv E (projector p) q = _
  rw [projector,AlgEquiv.apply_symm_apply]
  by_cases e : q = p
  · subst q; simp
  · simp [e]

lemma projector_mul_zero {x : E} (h : algebraMap E (loc p) x = 0) :
    projector p * x = 0 := by
  apply (PrimeSpectrum.toPiLocalizationEquiv E).injective
  rw [map_mul,map_zero]
  funext q
  change algebraMap E (loc q) (projector p) * algebraMap E (loc q) x = 0
  rw [projector_eq]
  split
  · subst q; exact mul_eq_zero_of_right _ h
  · exact zero_mul _

lemma trace_projector (k : Type*) [Field k] [Algebra k E] [Module.Finite k E]
    (p : PrimeSpectrum E) :
    LinearMap.trace k E (LinearMap.mul k E (projector p)) = (finrank k (loc p) : k) := by
  have : IsArtinianRing E := .of_finite k _
  have := loc_finite k p
  let f := (IsScalarTower.toAlgHom k E (loc p)).toLinearMap
  let g := LinearMap.mul k E (projector p)
  have hf : Function.Surjective f := IsArtinianRing.localization_surjective p.asIdeal.primeCompl _
  have hk : LinearMap.ker f ≤ LinearMap.ker g :=
    fun _ hx => LinearMap.mem_ker.mpr (projector_mul_zero p (LinearMap.mem_ker.mp hx))
  let u := f.liftOfSurjective hf ⟨g,hk⟩
  have hu : u ∘ₗ f = g := LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hf hk
  have hi : f ∘ₗ u = LinearMap.id := by
    ext z
    obtain ⟨x,rfl⟩ := hf z
    rw [LinearMap.comp_apply,← LinearMap.comp_apply u,hu]
    change algebraMap E (loc p) (projector p * x) = algebraMap E (loc p) x
    simp only [map_mul,projector_eq,↓reduceIte,one_mul]
  change LinearMap.trace k E g = _
  rw [← hu,LinearMap.trace_comp_comm',hi,LinearMap.trace_id]

end Discrete
end IsoComm.V19.Hilb.Cycle
