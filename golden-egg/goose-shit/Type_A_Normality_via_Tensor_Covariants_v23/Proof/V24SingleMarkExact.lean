import Proof.V23GeometricAffineWide
import Proof.V23GeometricRecognition

/-! # Testing short exact sequences of quasicoherent sheaves on affine charts -/

noncomputable section
namespace IsoComm.V23.SingleMark
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  V19.Hilb.Affine V19.Hilb.Affine.Descent Scheme.Modules
open scoped Classical ZeroObject
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

open V19.Hilb.Glued V19.Hilb.Geometric

lemma affine_sequence {R : CommRingCat.{0}} (S : ShortComplex (Spec R).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hs : (S.map moduleSpecΓFunctor).ShortExact) : S.ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (asIso S.X₁.fromTildeΓ) (asIso S.X₂.fromTildeΓ)
      (asIso S.X₃.fromTildeΓ) (fromTildeΓNatTrans.naturality S.f).symm
        (fromTildeΓNatTrans.naturality S.g).symm)
    (hs.map_of_exact (tilde.functor R))

variable {d : ℕ} {C : Atlas d}

abbrev atChart (C : Atlas d) (i : Patch d) :=
  restrictFunctor (Cartesian.chart C i)

abbrev onChart (C : Atlas d) (i : Patch d) :=
  atChart C i ⋙ moduleSpecΓFunctor

lemma chart_zero (M : C.scheme.Modules)
    (h : ∀ i, IsZero ((atChart C i).obj M)) : IsZero M := by
  have : IsIso (0 : M ⟶ 0) := check_atlas (C := C) (0 : M ⟶ 0) fun i =>
    (h i).isIso ((atChart C i).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso (0 : M ⟶ 0))

lemma from_charts (S : ShortComplex C.scheme.Modules)
    (hs : ∀ i, (S.map (atChart C i)).ShortExact) : S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ((S.exact_iff_isZero_homology).mpr ?_)
    (Abelian.mono_of_kernel_ι_eq_zero _ ?_) (Abelian.epi_of_cokernel_π_eq_zero _ ?_)
  · apply chart_zero (C := C)
    intro i
    have := (restrictAdjunction (Cartesian.chart C i)).isLeftAdjoint
    exact (((S.map (atChart C i)).exact_iff_isZero_homology).mp
      (hs i).exact).of_iso (S.mapHomologyIso (atChart C i)).symm
  · suffices IsZero (kernel S.f) from this.eq_of_src _ _
    apply chart_zero (C := C)
    intro i
    have : Mono ((atChart C i).map S.f) := (hs i).mono_f
    exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (atChart C i) S.f)
  · suffices IsZero (cokernel S.g) from this.eq_of_tgt _ _
    apply chart_zero (C := C)
    intro i
    have := (restrictAdjunction (Cartesian.chart C i)).isLeftAdjoint
    have : Epi ((atChart C i).map S.g) := (hs i).epi_g
    exact (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (atChart C i) S.g)

theorem from_sections (S : ShortComplex C.scheme.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hs : ∀ i, (S.map (onChart C i)).ShortExact) : S.ShortExact := by
  apply from_charts (C := C) S
  intro i
  have h₁ : (S.map (atChart C i)).X₁.IsQuasicoherent :=
    inferInstanceAs (((restrictFunctor (Cartesian.chart C i)).obj S.X₁).IsQuasicoherent)
  have h₂ : (S.map (atChart C i)).X₂.IsQuasicoherent :=
    inferInstanceAs (((restrictFunctor (Cartesian.chart C i)).obj S.X₂).IsQuasicoherent)
  have h₃ : (S.map (atChart C i)).X₃.IsQuasicoherent :=
    inferInstanceAs (((restrictFunctor (Cartesian.chart C i)).obj S.X₃).IsQuasicoherent)
  exact affine_sequence _ (hs i)


end IsoComm.V23.SingleMark
