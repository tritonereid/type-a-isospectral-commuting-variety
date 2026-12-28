import Proof.V23GeometricPoints
import Proof.V23GeometricRecognition

/-! # Exactness of a complex of quasicoherent sheaves can be checked chartwise -/
noncomputable section
namespace IsoComm.V23.Detection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine V19.Hilb.Geometric
open scoped Classical
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem zero_cover {d : ℕ} {C : Atlas d} (M : C.scheme.Modules)
    (h : ∀ S hS, IsZero (M.restrict (C.chartMap S hS))) : IsZero M := by
  have hi : IsIso (0 : M ⟶ M) := by
    apply Descent.check_atlas (C:=C)
    intro i
    rw [Functor.map_zero, ← (h i.val i.property).eq_of_src (𝟙 _) 0]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  rw [← IsIso.hom_inv_id (0 : M ⟶ M),zero_comp]

theorem affine_exact {R : CommRingCat.{0}} (S : ShortComplex (Spec R).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : (S.map moduleSpecΓFunctor).Exact) : S.Exact := by
  have he := h.map (tilde.functor R)
  let φ : (S.map moduleSpecΓFunctor).map (tilde.functor R) ⟶ S :=
    ⟨S.X₁.fromTildeΓ,S.X₂.fromTildeΓ,S.X₃.fromTildeΓ,
      (fromTildeΓNatTrans.naturality S.f).symm,
      (fromTildeΓNatTrans.naturality S.g).symm⟩
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso S.X₁.fromTildeΓ)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso S.X₂.fromTildeΓ)
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso S.X₃.fromTildeΓ)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp he

theorem cover_exact {d : ℕ} {C : Atlas d} (S : ShortComplex C.scheme.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : ∀ U hU, (S.map (chartFunctor (C.chartMap U hU))).Exact) :
    S.Exact := by
  apply S.exact_iff_isZero_homology.mpr
  apply zero_cover (C:=C)
  intro U hU
  let a := C.chartMap U hU
  have := (restrictAdjunction a).isLeftAdjoint
  let F := restrictFunctor a
  have he : (S.map F).Exact := by
    have : (S.map F).X₁.IsQuasicoherent := inferInstanceAs (S.X₁.restrict a).IsQuasicoherent
    have : (S.map F).X₂.IsQuasicoherent := inferInstanceAs (S.X₂.restrict a).IsQuasicoherent
    have : (S.map F).X₃.IsQuasicoherent := inferInstanceAs (S.X₃.restrict a).IsQuasicoherent
    exact affine_exact (S.map F) (h U hU)
  exact ((S.map F).exact_iff_isZero_homology.mp he).of_iso (S.mapHomologyIso F).symm

end IsoComm.V23.Detection
