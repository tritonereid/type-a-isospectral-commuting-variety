import Proof.V19Cech

/-!
# Exterior contractions on a finite Čech nerve

The ambient cochains assign a rational section to every subset.
The restriction and contraction operators satisfy the signed
exterior-algebra identities on these cochains.
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

abbrev Rows (t : ℕ) (M : Type) := Finset (Fin t) → M

variable {S : Finset (Fin t)} {i j : Fin t}

lemma sign_insert_self (K : Type) [Field K] (S : Finset (Fin t)) (i : Fin t) :
    sign K (insert i S) i = sign K S i := by
  simp [sign,Finset.filter_insert]

lemma sign_insert_lt (K : Type) [Field K] (hi : i ∉ S) (h : i < j) :
    sign K (insert i S) j = -sign K S j := by
  simpa only [Finset.erase_insert hi] using
    sign_erase_lt K (Finset.mem_insert_self i S) h

lemma sign_insert_gt (K : Type) [Field K] (hj : j ∉ S) (h : i < j) :
    sign K (insert j S) i = sign K S i := by
  simpa only [Finset.erase_insert hj] using
    (sign_erase_gt K (E := insert j S) h).symm

lemma sign_mix (K : Type) [Field K] (hi : i ∈ S) (hj : j ∉ S) :
    sign K S i * sign K (S.erase i) j + sign K S j * sign K (insert j S) i = 0 := by
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sign_insert_gt K hj h,sign_erase_lt K hi h,neg_mul,mul_comm,add_neg_cancel]
  · rw [sign_insert_lt K hj h,sign_erase_gt K h,mul_neg,mul_comm,add_neg_cancel]

lemma sign_insert_pair (K : Type) [Field K] (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    sign K S i * sign K (insert i S) j + sign K S j * sign K (insert j S) i = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sign_insert_lt K hi h,sign_insert_gt K hj h,mul_neg,mul_comm,neg_add_cancel]
  · rw [sign_insert_gt K hi h,sign_insert_lt K hj h,mul_neg,mul_comm,add_neg_cancel]

def up (K M : Type) [Field K] [AddCommGroup M] [Module K M] (i : Fin t) :
    Module.End K (Rows t M) where
  toFun F S := if i ∈ S then sign K S i • F (S.erase i) else 0
  map_add' F G := by funext S; by_cases h : i ∈ S <;> simp [h,smul_add]
  map_smul' a F := by funext S; by_cases h : i ∈ S <;> simp [h,smul_comm a]

def down (K M : Type) [Field K] [AddCommGroup M] [Module K M] (i : Fin t) :
    Module.End K (Rows t M) where
  toFun F S := if i ∈ S then 0 else sign K S i • F (insert i S)
  map_add' F G := by funext S; by_cases h : i ∈ S <;> simp [h,smul_add]
  map_smul' a F := by funext S; by_cases h : i ∈ S <;> simp [h,smul_comm a]

lemma up_apply (K : Type) [Field K] [Module K M] (i : Fin t) (F : Rows t M)
    (S : Finset (Fin t)) :
    up K M i F S = if i ∈ S then sign K S i • F (S.erase i) else 0 := rfl

lemma down_apply (K : Type) [Field K] [Module K M] (i : Fin t) (F : Rows t M)
    (S : Finset (Fin t)) :
    down K M i F S = if i ∈ S then 0 else sign K S i • F (insert i S) := rfl

lemma up_down_same (K : Type) [Field K] [Module K M] (i : Fin t) (F : Rows t M) :
    up K M i (down K M i F) + down K M i (up K M i F) = F := by
  funext S
  by_cases h : i ∈ S
  · have hs : sign K (S.erase i) i = sign K S i := by
      simpa only [Finset.insert_erase h] using (sign_insert_self K (S.erase i) i).symm
    simp [up_apply,down_apply,h,hs,smul_smul,sign_square]
  · simp [up_apply,down_apply,h,sign_insert_self,smul_smul,sign_square]

lemma up_down_ne (K : Type) [Field K] [Module K M] (h : i ≠ j) (F : Rows t M) :
    up K M i (down K M j F) + down K M j (up K M i F) = 0 := by
  funext S
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [up_apply,down_apply,hi,hj,Ne.symm h]
    · simp only [Pi.add_apply,up_apply,down_apply,
        Finset.mem_erase,Finset.mem_insert,hj,hi,and_false,or_true,ite_false,ite_true,
        Pi.zero_apply,smul_smul]
      rw [Finset.erase_insert_of_ne (Ne.symm h),← add_smul,sign_mix K hi hj,zero_smul]
  · simp [up_apply,down_apply,hi,h]

lemma down_down (K : Type) [Field K] [Module K M] (i j : Fin t) (F : Rows t M) :
    down K M i (down K M j F) + down K M j (down K M i F) = 0 := by
  funext S
  by_cases hi : i ∈ S
  · simp [down_apply,hi]
  by_cases hj : j ∈ S
  · simp [down_apply,hj]
  by_cases h : i = j
  · subst j
    simp [down_apply]
  simp only [Pi.add_apply,down_apply,Pi.zero_apply,
    Finset.mem_insert,h,Ne.symm h,hi,hj,or_false,ite_false,smul_smul]
  rw [Finset.insert_comm,← add_smul,sign_insert_pair K hi hj h,zero_smul]

def boundary (K : Type) [Field K] [Module K M] : Module.End K (Rows t M) :=
  ∑ i, up K M i

def contract (M : Type) [AddCommGroup M] [Module K M] :
    (Fin t → K) →ₗ[K] Module.End K (Rows t M) where
  toFun v := ∑ i : Fin t, v i • down K M i
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum,mul_smul]

lemma boundary_formula (K : Type) [Field K] [Module K M] (F : Rows t M)
    (S : Finset (Fin t)) :
    boundary K F S = ∑ i ∈ S, sign K S i • F (S.erase i) := by
  rw [boundary,LinearMap.sum_apply,Finset.sum_apply]
  simp [up_apply]

lemma contract_formula (v : Fin t → K) (F : Rows t M) :
    contract M v F = ∑ i, v i • down K M i F := by
  simp [contract,LinearMap.sum_apply]

lemma boundary_down (K : Type) [Field K] [Module K M] (j : Fin t) (F : Rows t M) :
    boundary K (down K M j F) + down K M j (boundary K F) = F := by
  rw [boundary,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single j]
  · exact up_down_same K j F
  · exact fun i _ h => up_down_ne K h F
  · simp

lemma boundary_contract (v : Fin t → K) (hv : ∑ i, v i = 1) (F : Rows t M) :
    boundary K (contract M v F) + contract M v (boundary K F) = F := by
  rw [contract_formula,contract_formula,map_sum,← Finset.sum_add_distrib]
  simp only [map_smul,← smul_add,boundary_down,← Finset.sum_smul,hv,one_smul]

lemma down_contract (i : Fin t) (v : Fin t → K) (F : Rows t M) :
    down K M i (contract M v F) + contract M v (down K M i F) = 0 := by
  rw [contract_formula,contract_formula,map_sum,← Finset.sum_add_distrib]
  simp only [map_smul,← smul_add,down_down,smul_zero,Finset.sum_const_zero]

lemma contract_pair (u v : Fin t → K) (F : Rows t M) :
    contract M u (contract M v F) + contract M v (contract M u F) = 0 := by
  rw [contract_formula u,contract_formula u,map_sum,← Finset.sum_add_distrib]
  simp only [map_smul,← smul_add,down_contract,smul_zero,Finset.sum_const_zero]

lemma contract_square [CharZero K] (v : Fin t → K) (F : Rows t M) :
    contract M v (contract M v F) = 0 := by
  have h := contract_pair v v F
  rw [← two_smul K,smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

end IsoComm.V19.Compress
