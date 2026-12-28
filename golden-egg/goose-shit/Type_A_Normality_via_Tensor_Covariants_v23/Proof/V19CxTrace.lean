import Proof.V19CxOrbit

/-!
# Detecting all joint eigenspaces by traces

Project to one input word, sum its orbit, and project back. The
result is multiplication by the (nonzero) cardinality of the
stabilizer. This works for arbitrary stable subquotients.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

def traceS (F : Raw n m) : Raw n m := ∑ τ, rawS n τ F

lemma traceS_apply (F : Raw n m) (σ : Orderings m) : traceS F σ = ∑ π, F π := by
  rw [traceS,Finset.sum_apply]
  exact Equiv.sum_comp (Equiv.mulLeft σ) F

lemma rawS_traceS (τ : Orderings m) (F : Raw n m) : rawS n τ (traceS F) = traceS F := by
  funext σ
  rw [rawS_apply,traceS_apply,traceS_apply]

def fiberSize (c t : Labels n m) : ℕ :=
  (Finset.univ.filter (fun σ : Orderings m => t = c ∘ σ)).card

lemma fiberSize_pos (c : Labels n m) (σ : Orderings m) : 0 < fiberSize c (c ∘ σ) :=
  Finset.card_pos.mpr ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

lemma traceS_block (c t : Labels n m) (F : Raw n m) (σ : Orderings m) :
    ev c (traceS (block c t F) σ) = entry c t F := by
  rw [traceS_apply,map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split <;> simp_all [block]

lemma entry_traceS_block (c t : Labels n m) (F : Raw n m) :
    entry c t (traceS (block c t F)) = (fiberSize c t : TestPoly n m) * entry c t F := by
  conv_lhs => unfold entry
  simp only [traceS_block,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,fiberSize]

lemma entry_block_traceS (c t u : Labels n m) (F : Raw n m) :
    entry c u (block c t (traceS (block c t F))) =
      entry c u ((fiberSize c t : TestPoly n m) • block c t F) := by
  rw [entry_block,entry_smul,entry_block,map_natCast]
  by_cases hu : u = t
  · subst u
    rw [ite_eq_left rfl,ite_eq_left rfl,entry_traceS_block]
  · rw [ite_eq_right hu,ite_eq_right hu,mul_zero]

variable {P : Ideal (TestPoly n m)} [P.IsPrime] {c : Labels n m}
    {M N : Submodule (TestPoly n m) (Raw n m)}

lemma natCast_outside (P : Ideal (TestPoly n m)) [P.IsPrime] {d : ℕ} (hd : 0 < d) :
    (d : TestPoly n m) ∉ P := by
  intro h
  have he : C ((d : ℂ)⁻¹) * (d : TestPoly n m) = 1 := by
    rw [← map_natCast (C (R := ℂ)),← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),map_one]
  have : (1 : TestPoly n m) ∈ P := he ▸ P.mul_mem_left (C ((d : ℂ)⁻¹)) h
  exact P.one_notMem this

theorem le_of_traces (hsep : Separated P c) (hM : Closed P c M) (hN : Closed P c N)
    (h : ∀ F ∈ M, traceS F ∈ N) : M ≤ N := by
  intro F hF
  rw [← sum_block c F]
  refine N.sum_mem fun t _ => ?_
  by_cases e : ∃ σ : Orderings m, t = c ∘ σ
  · obtain ⟨σ,rfl⟩ := e
    refine hN.saturated _ (natCast_outside P (fiberSize_pos c σ)) _ ?_
    exact hN.congr _ _ (fun u => entry_block_traceS c (c ∘ σ) u F)
      (hN.project hsep _ (h _ (hM.project hsep _ hF)))
  · have hzero : block c t F = 0 := by
      funext σ
      exact ite_eq_right (fun he => e ⟨σ,he⟩)
    rw [hzero]
    exact N.zero_mem

end IsoComm.V19.Cx
