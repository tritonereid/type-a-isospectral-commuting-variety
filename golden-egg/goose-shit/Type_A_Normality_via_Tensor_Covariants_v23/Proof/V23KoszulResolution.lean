import Proof.V23KoszulCokernel
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The invariant Koszul complex as a projective resolution -/

noncomputable section
namespace IsoComm.V23.Koszul
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {D ι M G : Type} [CommRing D] [AddCommGroup M] [Module D M]
  [Group G] [MulAction G ι] [Fintype ι] [DecidableEq ι]
  (σ : Representation D G M) (δ : ι → Module.End D M)
  (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))
  (h : ∀ i j, Commute (δ i) (δ j))

def fixedChain : ChainComplex (ModuleCat.{0} D) ℕ :=
  ChainComplex.of (fun q => ModuleCat.of D (fixedForm σ ι q))
    (fun q => ModuleCat.ofHom (fixedDiff σ δ hδ q))
    (fun q => ModuleCat.hom_ext (LinearMap.ext (fixed_diff_diff σ δ hδ h q)))

lemma fixedChain_d (q : ℕ) :
    (fixedChain σ δ hδ h).d (q+1) q = ModuleCat.ofHom (fixedDiff σ δ hδ q) :=
  ChainComplex.of_d (fun q => ModuleCat.of D (fixedForm σ ι q))
    (fun q => ModuleCat.ofHom (fixedDiff σ δ hδ q)) q

lemma fixedChain_bounded (q : ℕ) (hq : Fintype.card ι < q) :
    IsZero ((fixedChain σ δ hδ h).X q) :=
  ModuleCat.isZero_iff_subsingleton.mpr (fixed_bounded σ q hq)

variable {N : Type} [AddCommGroup N] [Module D N] (e : Hzero σ δ hδ ≃ₗ[D] N)

def augment : fixedForm σ ι 0 →ₗ[D] N :=
  e.toLinearMap.comp (LinearMap.range (fixedDiff σ δ hδ 0)).mkQ

lemma augment_surj : Function.Surjective (augment σ δ hδ e) :=
  e.surjective.comp (Submodule.mkQ_surjective _)

lemma augment_exact : Function.Exact (fixedDiff σ δ hδ 0) (augment σ δ hδ e) := by
  intro x
  rw [augment,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_eq_zero_iff _ e.injective,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

variable (hp : ∀ q : ℕ, Function.Exact (fixedDiff σ δ hδ (q+1)) (fixedDiff σ δ hδ q))

include hp in
lemma fixedChain_exact (i : ℕ) : (fixedChain σ δ hδ h).ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (i+1+1) (i+1) i (by simp) (by simp)]
  simp only [sc',shortComplexFunctor',fixedChain,ChainComplex.of_d]
  exact ModuleCat.shortComplex_exact _ (hp i)

variable [Fintype G] [Invertible (Fintype.card G : D)] [Module.Projective D M]

/-- Any identification of the invariant cokernel yields a resolution
with the original, explicitly given differentials. -/
def resolution : ProjectiveResolution (ModuleCat.of D N) where
  complex := fixedChain σ δ hδ h
  projective i := (IsProjective.iff_projective _).mp (fixed_projective σ i)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (augment σ δ hδ e),by
    rw [fixedChain_d]
    exact ModuleCat.hom_ext (augment_exact σ δ hδ e).linearMap_comp_eq_zero⟩
  quasiIso := ⟨fun i => by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        exact ⟨ModuleCat.shortComplex_exact _ (augment_exact σ δ hδ e),
          (ModuleCat.epi_iff_surjective _).mpr (augment_surj σ δ hδ e)⟩
      all_goals rfl
    | succ i =>
      rw [quasiIsoAt_iff_exactAt']
      · exact fixedChain_exact σ δ hδ h hp i
      · apply ChainComplex.exactAt_succ_single_obj⟩

lemma resolution_finite [Module.Finite D M] (q : ℕ) :
    Module.Finite D ((resolution σ δ hδ h e hp).complex.X q) :=
  fixed_finite σ q

end IsoComm.V23.Koszul
