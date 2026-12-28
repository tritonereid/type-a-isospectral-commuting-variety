import Proof.V24DepthInputDimension
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Tensoring the projective presentations

If a module has projective dimension at most one, tensoring a
projective presentation with an ideal keeps the first map injective:
the first syzygy is flat, and the ideal injects into the ring.
This proves the resolution bound without assuming that the incidence
ideals are flat over the full ambient coordinate ring.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

abbrev tens (M N : ModuleCat.{0} R) := ModuleCat.of R (M ⊗[R] N)

lemma cokernel_bound {M N K : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    [Module R M] [Module R N] [Module R K] (f : M →ₗ[R] N) (g : N →ₗ[R] K)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) d)
    (hN : HasProjectiveDimensionLE (ModuleCat.of R N) (d+1)) :
    HasProjectiveDimensionLE (ModuleCat.of R K) (d+1) := by
  let T := ModuleCat.shortComplexOfCompEqZero f g h.linearMap_comp_eq_zero
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact T h hf hg
  exact ht.hasProjectiveDimensionLT_X₃ (d+1) hM hN

lemma functions (T : ShortComplex (ModuleCat.{0} R)) (h : T.ShortExact) :
    Function.Exact T.f.hom T.g.hom ∧ Function.Injective T.f.hom ∧
      Function.Surjective T.g.hom :=
  ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp h.exact,
    (ModuleCat.mono_iff_injective _).mp h.mono_f, (ModuleCat.epi_iff_surjective _).mp h.epi_g⟩

theorem tensor_projective (P M : ModuleCat.{0} R) [Projective P]
    (h : HasProjectiveDimensionLE M d) :
    HasProjectiveDimensionLE (tens P M) d := by
  induction d generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    infer_instance
  | succ d ih =>
    let T := M.projectiveShortComplex
    have hs : T.ShortExact := M.shortExact_projectiveShortComplex
    have hm := (hs.hasProjectiveDimensionLT_X₃_iff d
      (inferInstanceAs (Projective T.X₂))).mp h
    have : Projective (tens P T.X₂) := by infer_instance
    obtain ⟨he,hf,hg⟩ := functions T hs
    exact cokernel_bound (T.f.hom.lTensor P) (T.g.hom.lTensor P)
      (lTensor_exact P he hg) (Module.Flat.lTensor_preserves_injective_linearMap _ hf)
      (LinearMap.lTensor_surjective P hg) (ih _ hm)
      (inferInstanceAs (HasProjectiveDimensionLE (tens P T.X₂) (d+1)))

lemma tensor_injective (I : Ideal R) {M N : ModuleCat.{0} R} [Module.Flat R M]
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (f.rTensor I) := by
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M:=M)
    I.subtype I.subtype_injective
  have he := Module.Flat.rTensor_preserves_injective_linearMap (M:=R) f hf
  have h : Function.Injective (f.rTensor R ∘ₗ I.subtype.lTensor M) := he.comp hi
  rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor] at h
  exact Function.Injective.of_comp h

theorem tensor_ideal (P : ModuleCat.{0} R) (I : Ideal R)
    (hP : HasProjectiveDimensionLE P 1)
    (hI : HasProjectiveDimensionLE (ModuleCat.of R I) d) :
    HasProjectiveDimensionLE (tens P (ModuleCat.of R I)) (d+1) := by
  let T := P.projectiveShortComplex
  have hs : T.ShortExact := P.shortExact_projectiveShortComplex
  have hm := (hs.hasProjectiveDimensionLT_X₃_iff 0
    (inferInstanceAs (Projective T.X₂))).mp hP
  have : Projective T.X₁ := (projective_iff_hasProjectiveDimensionLE_zero _).mpr hm
  have : Module.Projective R T.X₁ := ModuleCat.projective_of_module_projective _
  obtain ⟨he,hf,hg⟩ := functions T hs
  exact cokernel_bound (T.f.hom.rTensor I) (T.g.hom.rTensor I)
    (rTensor_exact I he hg) (tensor_injective (M:=T.X₁) (N:=T.X₂) I T.f.hom hf)
    (LinearMap.rTensor_surjective I hg) (tensor_projective T.X₁ _ hI)
    (tensor_projective T.X₂ (ModuleCat.of R I) (hasProjectiveDimensionLT_of_ge (ModuleCat.of R I) (d+1) (d+2) (by omega)))

end IsoComm.V23.DepthInput
