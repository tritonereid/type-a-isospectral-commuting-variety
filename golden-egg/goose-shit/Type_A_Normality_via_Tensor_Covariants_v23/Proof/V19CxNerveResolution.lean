import Proof.V19CxNerveProjective
import Proof.V19CxNerveExact
import Proof.V19CxNerveUnit
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# A finite projective resolution of the constant module on the intersection poset
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


open HomologicalComplex

variable (R : Type) [CommRing R] (t : ℕ)

def simplex : ChainComplex (Diagram R t) ℕ :=
  ChainComplex.of (fun i => free R t (i+1)) (fun i => boundary R t (i+1))
    (fun i => boundary_boundary R t (i+1))

instance (i : ℕ) : Projective ((simplex R t).X i) := by
  change Projective (free R t (i+1))
  infer_instance

lemma simplex_exact (i : ℕ) : (simplex R t).ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (i+1+1) (i+1) i (by simp) (by simp)]
  simp only [sc',shortComplexFunctor',simplex,ChainComplex.of_d]
  exact exact_boundaries R t (i+1)

lemma d10 : (simplex R t).d 1 0 = boundary R t 1 :=
  ChainComplex.of_d (fun i => free R t (i+1)) (fun i => boundary R t (i+1)) 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
def augmented : ProjectiveResolution (free R t 0) where
  complex := simplex R t
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨boundary R t 0,by
    rw [d10]
    exact boundary_boundary R t 0⟩
  quasiIso := ⟨fun i => by
    cases i
    · rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_boundaries R t 0,by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp; erw [Category.id_comp])
          (by dsimp; erw [Category.id_comp])
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply simplex_exact
      · apply ChainComplex.exactAt_succ_single_obj⟩

def resolution : ProjectiveResolution (const R t) where
  complex := (augmented R t).complex
  π := (augmented R t).π ≫ (ChainComplex.single₀ _).map (constIso R t).hom
  quasiIso := by infer_instance

end IsoComm.V19.Cech.Nerve

