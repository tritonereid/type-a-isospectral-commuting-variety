import Proof.V19CxGlobal
import Proof.V19DepthOrbit
import Proof.V19McKay

/-!
# Global operators are polynomial tuples, one copy of the common incidence ideal per ordering
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring Equiv Curve Procesi

variable {J : Finset (Fin n)} {F : Op n m}

lemma separation (n : ℕ) (b : Box m) (σ : Orderings m) :
    ∑ j, (sep n b).left j * qPoly σ ((sep n b).right j) =
      if σ = 1 then delta n b else 0 := by
  have h := (sep n b).formula σ
  by_cases hσ : σ = 1
  · simp [hσ] at h ⊢
    exact h
  rw [ite_eq_right hσ] at h ⊢
  have hne : ((Perm.sign σ : ℤ) : R n m) ≠ 0 :=
    (IsUnit.map (Int.castRingHom (R n m)) (Perm.sign σ).isUnit).ne_zero
  apply mul_left_cancel₀ hne
  rw [mul_zero,Finset.mul_sum,← h]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma separation_shift (n : ℕ) (b : Box m) (σ τ : Orderings m) :
    ∑ j, embed n m ((sep n b).left j) *
      perm n τ (perm n σ⁻¹ (embed n m ((sep n b).right j))) =
      if τ = σ then embed n m (delta n b) else 0 := by
  simp only [perm_embed,← qPoly_mul,← map_mul,← map_sum,separation,
    mul_inv_eq_one,apply_ite (embed n m),map_zero]

lemma extract (F : Op n m) (b : Box m) (σ : Orderings m) :
    ∑ j, embed n m ((sep n b).left j) *
      applyOp F (perm n σ⁻¹ (embed n m ((sep n b).right j))) =
      embed n m (delta n b) * F σ := by
  simp only [applyOp,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (τ : Orderings m) :
      ∑ j, embed n m ((sep n b).left j) *
        (F τ * perm n τ (perm n σ⁻¹ (embed n m ((sep n b).right j)))) =
        (if τ = σ then embed n m (delta n b) else 0) * F τ := by
    rw [← separation_shift,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc,mul_comm (F τ)]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma extract_mem (h : F ∈ operators S J) (b : Box m) (σ : Orderings m) :
    embed n m (delta n b) * F σ ∈ sections S J := by
  rw [← extract]
  refine (sections S J).sum_mem fun j _ => mul_section (poly_mem _ _) ?_
  rw [perm_embed]
  exact mem_ops.mp h _

lemma global_component (h : ∀ S : Finset (Fin (count n m)), S.Nonempty → F ∈ operators S J)
    (σ : Orderings m) : ∃ p ∈ supportIdeal m J, embed n m p = F σ := by
  have hd (b : Box m) := global_plain.mp (fun S hS => extract_mem (h S hS) b σ)
  obtain ⟨p,hp,hp'⟩ := hd (powers m)
  obtain ⟨q,_,hq'⟩ := hd (yPowers m)
  have hu : embed n m (delta n (powers m)) ≠ 0 := mt embed_zero.mp (powers_ne _ _)
  have hv : embed n m (delta n (yPowers m)) ≠ 0 := mt embed_zero.mp (yPowers_ne _ _)
  obtain ⟨r,hr⟩ := two_fractions (p:=p) (q:=q) (x:=F σ) (powers_ne n m) (yPowers_ne n m)
    (relPrime_powers n m) (by rw [hp',mul_div_cancel_left₀ _ hu])
    (by rw [hq',mul_div_cancel_left₀ _ hv])
  rw [← hr,← map_mul,(embed_inj n m).eq_iff] at hp'
  refine ⟨r,mem_supportIdeal.mpr fun i hi k => ?_,hr⟩
  have he := mem_supportIdeal.mp hp i hi k
  rw [hp',map_mul,graph_delta] at he
  exact (mul_eq_zero.mp he).resolve_left (powers_ne _ _)

theorem global_twist :
    (∀ S : Finset (Fin (count n m)), S.Nonempty → F ∈ operators S J) ↔
      ∀ σ, ∃ p ∈ supportIdeal m J, embed n m p = F σ := by
  refine ⟨global_component,fun h S hS => mem_ops.mpr fun p => ?_⟩
  refine (sections S J).sum_mem fun σ _ => ?_
  rw [mul_comm]
  exact mul_section (perm_mem (poly_mem _ _) _) (global_plain.mpr (h σ) S hS)

end IsoComm.V19.Hilb.Incidence
