import Proof.V24DepthInputDepth
import Proof.V24DepthInputTensor
import Mathlib.RingTheory.LocalRing.Module

/-!
# Resolutions by finite free modules

We keep the short exact sequences presenting the successive syzygies.
Over a Noetherian local ring the projective bound for a finite module
yields such a resolution. Conversely this data itself implies the bound.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

/-- A resolution of length at most d, specified by a finite free cover at
each step and the actual kernel as the next module. -/
inductive FreeResolution (R : Type) [CommRing R] : ModuleCat.{0} R → ℕ → Prop
  | zero (M : ModuleCat.{0} R) [Module.Free R M] [Module.Finite R M] : FreeResolution R M 0
  | step (M : ModuleCat.{0} R) {d n : ℕ} (g : (Fin n → R) →ₗ[R] M)
      (hg : Function.Surjective g)
      (next : FreeResolution R (ModuleCat.of R (LinearMap.ker g)) d) : FreeResolution R M (d+1)

lemma syzygy_iff {M : ModuleCat.{0} R} {F : Type} [AddCommGroup F] [Module R F]
    [Module.Projective R F] (g : F →ₗ[R] M) (hg : Function.Surjective g) (d : ℕ) :
    HasProjectiveDimensionLE M (d+1) ↔
      HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker g)) d := by
  let T := ModuleCat.shortComplexOfCompEqZero _ _ g.exact_subtype_ker_map.linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T g.exact_subtype_ker_map
    (LinearMap.ker g).subtype_injective hg
  exact hT.hasProjectiveDimensionLT_X₃_iff d (inferInstanceAs (Projective (ModuleCat.of R F)))

lemma FreeResolution.bound {M : ModuleCat.{0} R} (h : FreeResolution R M d) :
    HasProjectiveDimensionLE M d := by
  induction h with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    infer_instance
  | step _ g hg _ ih => exact (syzygy_iff g hg _).mpr ih

theorem finite_free_of_bound [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{0} R) [Module.Finite R M] (h : HasProjectiveDimensionLE M d) :
    FreeResolution R M d := by
  induction d generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact .zero M
  | succ d ih =>
    obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R M
    exact .step M g hg (ih (ModuleCat.of R (LinearMap.ker g)) ((syzygy_iff g hg d).mp h))

theorem FreeResolution.depth [IsNoetherianRing R] [IsLocalRing R]
    {M : ModuleCat.{0} R} (h : FreeResolution R M d) (I : Ideal R) (hi : I ≠ ⊤) :
    I.depth (ModuleCat.of R R) ≤ I.depth M + d :=
  depth_from_projective I hi M h.bound

end IsoComm.V23.DepthInput
