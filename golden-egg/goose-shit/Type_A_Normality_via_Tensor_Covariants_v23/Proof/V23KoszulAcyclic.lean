import Proof.V23KoszulTerms
import Proof.V23KoszulContraction
import Proof.Acyclic
import Proof.V19TestDepth
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Positive exactness in the expected codimension

The depth test for saturation is applied to the truncation starting in
degree one. This only requires depth equal to the length of the complex,
even for the last nonzero term.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open IsoComm.Acyclic

variable {D ι M : Type} [CommRing D] [AddCommGroup M] [Module D M]
  [Fintype ι] [DecidableEq ι] (δ : ι → Module.End D M)

/-- All coefficients killing positive homology, without assuming
positive exactness. -/
def annPositive : Ideal D where
  carrier := {a | ∀ (q : ℕ) (z : Form D ι M (q+1)), diff δ q z = 0 →
    a • z ∈ LinearMap.range (diff δ (q+1))}
  zero_mem' := fun q z _ => by simp
  add_mem' := by
    intro a b ha hb q z hz
    rw [add_smul]
    exact (LinearMap.range _).add_mem (ha q z hz) (hb q z hz)
  smul_mem' := by
    intro a b hb q z hz
    rw [smul_assoc]
    exact (LinearMap.range _).smul_mem a (hb q z hz)

variable (M) [Module.Finite D M] [Module.Projective D M]

lemma projective_depth (I : Ideal D) :
    I.depth (ModuleCat.of D D) ≤ I.depth (ModuleCat.of D M) := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' D M
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  let p (i : Fin n) : M →ₗ[D] D := (LinearMap.proj i).comp g
  let j (i : Fin n) : D →ₗ[D] M := f.comp (LinearMap.single D (fun _ : Fin n => D) i)
  have hsplit : ∑ i, (j i).comp (p i) = LinearMap.id := by
    apply LinearMap.ext
    intro m
    rw [LinearMap.sum_apply]
    change ∑ i, f (Pi.single i (g m i)) = m
    rw [← map_sum,Finset.univ_sum_single]
    exact DFunLike.congr_fun hg m
  exact V19.Hyper.split_depth (N := fun _ : Fin n => D)
    (ModuleCat.of D (Shrink (D ⧸ I))) p j hsplit (fun _ => le_rfl)

variable {M} [IsNoetherianRing D]

theorem positive_exact (hδ : ∀ i j, Commute (δ i) (δ j))
    (I : Ideal D) (hoff : I ≤ (annPositive δ).radical)
    (hdepth : (Fintype.card ι : ℕ∞) ≤ I.depth (ModuleCat.of D D)) (q : ℕ) :
    Function.Exact (diff δ (q+1)) (diff δ q) := by
  have h (i : ℕ) : Bound I i (ModuleCat.of D (Form D ι M (i+1))) := by
    rcases le_or_gt (i+1) (Fintype.card ι) with hi | hi
    · have := form_finite D ι M (i+1)
      have := form_projective D ι M (i+1)
      exact le_trans (Nat.cast_le.mpr hi) (hdepth.trans (projective_depth _ I))
    · exact (bound_criterion I).trivial i _ (bounded D ι M _ hi)
  have ho : ExactOff (Form D ι M) (diff δ) I := by
    intro i z hz a ha
    obtain ⟨k,hk⟩ := hoff ha
    exact ⟨k,hk i z hz⟩
  have ac := acyclic_depth (fun i => Form D ι M (i+1)) (fun i => diff δ (i+1))
    (I := I) (fun i => LinearMap.ext (diff_diff δ hδ (i+1)))
    ⟨Fintype.card ι,fun i hi => bounded D ι M (i+1) (Nat.lt_succ_of_le hi)⟩
    (fun i => ho (i+1)) h
  intro z
  exact ⟨fun hz => ac.saturated q z (ho q z hz),by
    rintro ⟨w,rfl⟩
    exact diff_diff δ hδ q w⟩

end IsoComm.V23.Koszul
