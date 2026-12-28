import Proof.V19CxInverse

/-!
# A chartwise surjection onto the universal ideal from copies of the dual Procesi transform
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Interpolation

variable {s : ℕ}

def project (g : Fin s → R n m) : (Fin s → Op n m) →ₗ[K n m] K n m where
  toFun F := ∑ t, alt n m (F t) * embed n m (g t)
  map_add' F G := by simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r F := by simp [Finset.mul_sum,mul_assoc]

lemma project_apply (g : Fin s → R n m) (F : Fin s → Op n m) :
    project g F = ∑ t, alt n m (F t) * embed n m (g t) := rfl

variable {g : Fin s → R n m} (hg : Ideal.span (Set.range g) = num m i)

include hg
lemma project_mem (a : ↥S) {F : Fin s → Op n m} (hF : ∀ t, F t ∈ operators S ∅) :
    project g F ∈ sections S {i} := by
  rw [project_apply]
  refine (sections S {i}).sum_mem fun t _ => alt_num (hF t) a ?_
  rw [← hg]
  exact Ideal.subset_span (Set.mem_range_self t)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

theorem project_surj (a : ↥S) {x : K n m} (hx : x ∈ sections S {i}) :
    ∃ F : Fin s → Op n m, (∀ t, F t ∈ operators S ∅) ∧ project g F = x := by
  rw [in_sections] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  rw [idealProduct,Finset.prod_singleton] at hx
  have h := numerator a i hx
  rw [← hg,Ideal.map_span,← Set.range_comp] at h
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  choose F hF hF' using fun t => alt_surjective a (u t)
  refine ⟨F,hF,?_⟩
  have hne : embed n m (delta n (box a)) ≠ 0 :=
    mt embed_zero.mp (index n m a.val).property
  apply mul_left_cancel₀ hne
  rw [project_apply,Finset.mul_sum]
  have h' := congrArg (ordered n m S).val hu
  rw [map_sum] at h'
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h'
  rw [← mul_assoc,mul_comm (embed n m _),hF']
  rfl

omit hg in
theorem projection (i : Fin n) (m : ℕ) :
    ∃ (s : ℕ) (f : (Fin s → Op n m) →ₗ[K n m] K n m),
      (∀ S : Finset (Fin (count n m)), S.Nonempty →
        ∀ F, (∀ t, F t ∈ operators S ∅) → f F ∈ sections S {i}) ∧
      (∀ S : Finset (Fin (count n m)), S.Nonempty →
        ∀ x ∈ sections S {i}, ∃ F, (∀ t, F t ∈ operators S ∅) ∧ f F = x) := by
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (num m i))
  refine ⟨s,project g,?_,?_⟩
  · rintro S ⟨a,ha⟩ F hF
    exact project_mem hg ⟨a,ha⟩ hF
  · rintro S ⟨a,ha⟩ x hx
    exact project_surj hg ⟨a,ha⟩ hx

end IsoComm.V19.Hilb.Incidence
