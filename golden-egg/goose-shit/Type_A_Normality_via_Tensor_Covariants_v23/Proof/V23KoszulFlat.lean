import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Stability

/-!
# Specializing a resolution of a relatively flat module

For an augmented exact chain of flat modules with flat augmentation
target, kernels are flat and the chain stays exact after tensoring with
an arbitrary module. In particular a closed point of the parameter
space need not be flat.
-/

noncomputable section
namespace IsoComm.V23.Koszul

variable {R M N P Q : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

lemma flat_left [Module.Flat R N] [Module.Flat R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ u hu
  have hi : Function.Injective ((u.rTensor N).comp (f.lTensor A)) :=
    (Module.Flat.rTensor_preserves_injective_linearMap u hu).comp
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h A)
  rw [LinearMap.rTensor_comp_lTensor,← LinearMap.lTensor_comp_rTensor] at hi
  exact Function.Injective.of_comp (f := f.lTensor B) hi

lemma exact_range_restrict {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (h : Function.Exact f g) : Function.Exact f g.rangeRestrict := by
  intro n
  rw [← h n]
  exact Subtype.ext_iff

lemma exact_range_ι {g : N →ₗ[R] P} {u : P →ₗ[R] Q} (h : Function.Exact g u) :
    Function.Exact (LinearMap.range g).subtype u := by
  intro p
  rw [h p]
  exact ⟨fun hp => ⟨⟨p,hp⟩,rfl⟩,by rintro ⟨p,rfl⟩; exact p.property⟩

lemma tensor_step (A : Type) [AddCommGroup A] [Module R A]
    [Module.Flat R P] [Module.Flat R Q]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (u : P →ₗ[R] Q)
    (h : Function.Exact f g) (h' : Function.Exact g u) (hu : Function.Surjective u) :
    Module.Flat R (LinearMap.range g) ∧ Function.Exact (f.rTensor A) (g.rTensor A) := by
  let i := (LinearMap.range g).subtype
  have hi : Function.Injective i := Submodule.subtype_injective _
  have he := exact_range_ι h'
  refine ⟨flat_left i u hi hu he,?_⟩
  have hinj := (LinearMap.lTensor_inj_iff_rTensor_inj A i).mp
    (LinearMap.lTensor_injective_of_exact_of_flat u hu i hi he A)
  have hfg := rTensor_exact A (exact_range_restrict h) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  have eq : g.rTensor A = (i.rTensor A).comp (g.rangeRestrict.rTensor A) := by
    rw [← LinearMap.rTensor_comp]
    rfl
  rw [eq]
  exact hfg.comp_injective _ hinj (map_zero _)

theorem tensor_chain (A : Type) [AddCommGroup A] [Module R A]
    (K : ℕ → Type) [∀ q, AddCommGroup (K q)] [∀ q, Module R (K q)]
    (d : ∀ q, K (q+1) →ₗ[R] K q) (v : K 0 →ₗ[R] Q) [Module.Flat R Q]
    (hf : ∀ q, Module.Flat R (K q))
    (he : ∀ q, Function.Exact (d (q+1)) (d q))
    (h₀ : Function.Exact (d 0) v) (hv : Function.Surjective v) (q : ℕ) :
    Function.Exact ((d (q+1)).rTensor A) ((d q).rTensor A) := by
  suffices ∀ j, Module.Flat R (LinearMap.range (d j)) ∧
      Function.Exact ((d (j+1)).rTensor A) ((d j).rTensor A) from (this q).2
  intro j
  induction j with
  | zero =>
    have := hf 0
    exact tensor_step A _ _ v (he 0) h₀ hv
  | succ j ih =>
    have := hf (j+1)
    have := ih.1
    exact tensor_step A _ _ (d j).rangeRestrict (he (j+1)) (exact_range_restrict (he j))
      (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)

end IsoComm.V23.Koszul
