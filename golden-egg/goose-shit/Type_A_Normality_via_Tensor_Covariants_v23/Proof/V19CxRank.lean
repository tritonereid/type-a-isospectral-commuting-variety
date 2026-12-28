import Proof.V19CxHomotopy

/-!
# An alternating composite vanishes beyond the rank of the weights

Expand the row used by the next contraction. An index that has been
used cannot contribute a second time, because exterior contractions
anticommute. This counts the surviving terms without determinants.
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

variable (W : Weights t K) {r : ℕ}

def RankBound (r : ℕ) : Prop :=
  ∃ (u : Fin t → Fin r → K) (v : Fin r → Fin t → K), ∀ i, W i = ∑ k, u i k • v k

variable [CharZero K]

lemma last_zero_aux (u : Fin t → Fin r → K) (v : Fin r → Fin t → K)
    (h : ∀ i, W i = ∑ k, u i k • v k) (S : Finset (Fin t))
    (I : Finset (Fin r)) (hi : I.card < S.card) (F : Rows t M)
    (hk : ∀ k ∉ I, contract M (v k) F = 0) : last W F S = 0 := by
  induction S using first_induction generalizing F I with
  | empty => simp at hi
  | cons i S hmin ih =>
    rw [last_insert W hmin,h,map_sum,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul,LinearMap.smul_apply,map_smul,Pi.smul_apply]
    by_cases he : k ∈ I
    · have hlt : (I.erase k).card < S.card := by
        rw [Finset.card_insert_of_notMem hmin.notMem] at hi
        have hm := Finset.card_erase_add_one he
        omega
      have hz (l : Fin r) (hmem : l ∉ I.erase k) :
          contract M (v l) (contract M (v k) F) = 0 := by
        by_cases hl : l = k
        · subst l; exact contract_square _ _
        have hpair := contract_pair (v l) (v k) F
        rw [hk l (fun hL => hmem (Finset.mem_erase.mpr ⟨hl,hL⟩)),map_zero,add_zero] at hpair
        exact hpair
      rw [ih _ hlt _ hz,smul_zero]
    · rw [hk _ he,map_zero,Pi.zero_apply,smul_zero]

theorem last_zero (hr : RankBound W r) (F : Rows t M) (S : Finset (Fin t))
    (h : r < S.card) : last W F S = 0 := by
  obtain ⟨u,v,hu⟩ := hr
  exact last_zero_aux W u v hu S Finset.univ (by simpa using h) F (by simp)

theorem primitive (hw : ∀ i, ∑ j, W i j = 1) (hr : RankBound W r)
    (F : Rows t M) (hz : boundary K F = 0) (S : Finset (Fin t)) (h : r < S.card) :
    boundary K (hom W F) S = F S := by
  have e := homotopy W hw F S
  rw [hz,map_zero,Pi.zero_apply,add_zero,last_zero W hr F S h,sub_zero] at e
  exact e

end IsoComm.V19.Compress
