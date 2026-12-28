import Proof.V19DepthCov
import Proof.V19CxDecomp
import Proof.V19CovGenerate

/-!
# Lemma 4.5

These estimates hold on every diagonal stratum, without a lower bound
on codimension or a support hypothesis. We prove them for the ideal of
the stratum in the stalk and for the maximal ideal of that stalk.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Cx Acyclic
open scoped Classical

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
  (d : ℕ) (x : Ambient n m) (hx : x ∈ s.locus)

include hx in
theorem bound_stalkDepth {J : Ideal (Localization.AtPrime x.asIdeal)}
    (hJ : s.stalkIdeal x.asIdeal ≤ J) :
    (s.bound d : ℕ∞) ≤ Depth.stalkDepth x.asIdeal J (term n m d) :=
  s.depth_of_decomposition d x hx
    (fun E => decomp (D:=E.val) (cov_generated n E.val.card)) hJ

include hx in
theorem bound_alongDepth :
    (s.bound d : ℕ∞) ≤ s.alongDepth x.asIdeal (term n m d) :=
  s.bound_stalkDepth d x hx le_rfl

include hx in
theorem bound_localDepth :
    (s.bound d : ℕ∞) ≤ localDepth x.asIdeal (term n m d) :=
  s.bound_stalkDepth d x hx (s.stalkIdeal_le_maximal x.asIdeal
    (((show (PrimeStratum x.asIdeal).diagonal = s.diagonal from hx).symm.le).trans
      (prime_diagonal_le _)))

include hx in
theorem doubled_alongDepth (hz : Function.Injective s.z) :
    (↑(2 * (s.rank - d)) : ℕ∞) ≤ s.alongDepth x.asIdeal (term n m d) := by
  rw [← s.bound_of_inj hz]
  exact s.bound_alongDepth d x hx

lemma estimate {e : ℕ∞} (h : (s.bound d : ℕ∞) ≤ e) :
    (↑(s.rank - d) : ℕ∞) ≤ e ∧
      (d < s.rank → Function.Injective s.z → (↑(s.rank - d) : ℕ∞) < e) := by
  refine ⟨le_trans (Nat.cast_le.mpr s.le_bound) h,fun hd hz => lt_of_lt_of_le ?_ h⟩
  rw [s.bound_of_inj hz]
  exact Nat.cast_lt.mpr (by omega)

include hx in
theorem lemma45 :
    (↑(s.rank - d) : ℕ∞) ≤ s.alongDepth x.asIdeal (term n m d) ∧
    (d < s.rank → Function.Injective s.z →
      (↑(s.rank - d) : ℕ∞) < s.alongDepth x.asIdeal (term n m d)) :=
  s.estimate d (s.bound_alongDepth d x hx)

include hx in
theorem lemma45_local :
    (↑(s.rank - d) : ℕ∞) ≤ localDepth x.asIdeal (term n m d) ∧
    (d < s.rank → Function.Injective s.z →
      (↑(s.rank - d) : ℕ∞) < localDepth x.asIdeal (term n m d)) :=
  s.estimate d (s.bound_localDepth d x hx)

end IsoComm.V19.Stratum
