import Proof.V19CovSmoothSelect
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From residue-field tangent tests to local vector fields

The selected differentials generate the localized module by Nakayama.
At the generic point they are a basis, so the dual vector fields have
regular coefficients in the local ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap IsLocalRing TensorProduct
open scoped Classical
variable {k B C K : Type*} [Field k] [CommRing B] [CommRing C]

theorem dual_detect [IsLocalRing C] {M : Type*} [AddCommGroup M] [Module C M]
    [Module.Finite C M] (N : Submodule C M)
    (h : ∀ f : M →ₗ[C] ResidueField C, (∀ x ∈ N, f x = 0) → f = 0) : N = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff,← IsLocalRing.subsingleton_tensorProduct (R := C)]
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  rw [← Module.forall_dual_apply_eq_zero_iff (ResidueField C)]
  intro f
  obtain ⟨y,rfl⟩ := TensorProduct.mk_surjective C (M ⧸ N) (ResidueField C)
    Ideal.Quotient.mk_surjective x
  obtain ⟨z,rfl⟩ := N.mkQ_surjective y
  let F := ((f.restrictScalars C).comp (TensorProduct.mk C (ResidueField C) (M ⧸ N) 1)).comp N.mkQ
  have hF : F = 0 := h F (by
    intro v hv
    have he : N.mkQ v = 0 := Submodule.Quotient.mk_eq_zero N |>.mpr hv
    rw [LinearMap.comp_apply,he,map_zero])
  exact LinearMap.congr_fun hF z

variable [Algebra k B] [Algebra k C] [Algebra B C] [IsScalarTower k B C]
variable [Algebra.FormallyEtale B C] {t : ℕ}

lemma dspan [IsLocalRing C] [Algebra.EssFiniteType k C] (x : Fin t → B)
    (h : ∀ D : Derivation k B (ResidueField C), (∀ i, D (x i) = 0) → D = 0) :
    Submodule.span C (Set.range fun i => KaehlerDifferential.D k C (algebraMap B C (x i))) = ⊤ := by
  apply dual_detect
  intro f hf
  let D := (f.compDer (KaehlerDifferential.D k C)).compAlgebraMap B
  have hd : D = 0 := h D (fun i => hf _ (Submodule.subset_span ⟨i,rfl⟩))
  apply (KaehlerDifferential.isBaseChange_of_formallyEtale k B C).algHom_ext'
  apply Derivation.liftKaehlerDifferential_unique
  apply Derivation.ext
  intro u
  change f (KaehlerDifferential.map k k B C (KaehlerDifferential.D k B u)) = 0
  rw [KaehlerDifferential.map_D]
  exact DFunLike.congr_fun hd u

variable [Field K] [Algebra k K] [Algebra B K] [Algebra C K] [IsScalarTower k B K]
  [IsScalarTower B C K]

abbrev push (C : Type*) [CommRing C] [Algebra k C] [Algebra B C] [IsScalarTower k B C]
    [Algebra.FormallyEtale B C] [Algebra C K] [IsScalarTower B C K] (D : Derivation k B K) :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale k B C).lift D.liftKaehlerDifferential

lemma push_apply (D : Derivation k B K) (a : B) :
    push C D (KaehlerDifferential.D k C (algebraMap B C a)) = D a := by
  rw [← KaehlerDifferential.map_D k k B C,push,IsBaseChange.lift_eq,
    Derivation.liftKaehlerDifferential_comp_D]

variable {x : Fin t → B}
variable (hs : Submodule.span C (Set.range fun i =>
  KaehlerDifferential.D k C (algebraMap B C (x i))) = ⊤)
include hs

lemma push_test (D : Derivation k B K) (h : ∀ i, D (x i) = 0) : D = 0 := by
  have hk : LinearMap.ker (push C D) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((push_apply D (x i)).trans (h i))
  apply Derivation.ext
  intro a
  rw [← push_apply (C := C) D a,LinearMap.ker_eq_top.mp hk]
  rfl

lemma localize_dual (hinj : Function.Injective (algebraMap C K)) (D : Derivation k B K)
    (z : Fin t → C) (hz : ∀ i, D (x i) = algebraMap C K (z i)) :
    ∃ E : Derivation k C C, ∀ i, E (algebraMap B C (x i)) = z i := by
  let f := Algebra.linearMap C K
  have hle : LinearMap.range (push C D) ≤ LinearMap.range f := by
    rw [LinearMap.range_le_iff_comap]
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨z i, ((push_apply D (x i)).trans (hz i)).symm⟩
  let g := (push C D).codRestrict (LinearMap.range f) (fun u => hle (mem_range_self _ u))
  let e := LinearEquiv.ofInjective f hinj
  refine ⟨(e.symm.toLinearMap.comp g).compDer (KaehlerDifferential.D k C),fun i => ?_⟩
  change e.symm (g (KaehlerDifferential.D k C (algebraMap B C (x i)))) = z i
  apply e.symm_apply_eq.mpr
  apply Subtype.ext
  exact (push_apply D _).trans (hz i)

end IsoComm.V19.Hilb.Smooth
