import Proof.V19CxRank

/-!
# Regularity of the homotopy at a given intersection

The denominator qⱼ clears a cochain entry from the additional chart j.
An admissible row of weights is divisible by these denominators on the
intersection. Each contraction preserves the same denominator bound.
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

variable (A : AddSubgroup M) (q : Fin t → K) (W : Weights t K)

def Ready (F : Rows t M) : Prop := ∀ T, (∏ j ∈ T, q j) • F T ∈ A

def Admissible (i : Fin t) : Prop :=
  ∀ (j : Fin t) (x : M), q j • x ∈ A → W i j • x ∈ A

lemma sign_mem (K : Type) [Field K] [Module K M] (T : Finset (Fin t)) (j : Fin t)
    {x : M} (hx : x ∈ A) : sign K T j • x ∈ A := by
  unfold sign
  generalize (T.filter (· < j)).card = a
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    rw [pow_succ',mul_smul,neg_one_smul]
    exact A.neg_mem ih

lemma ready_contract {F : Rows t M} (hf : Ready A q F)
    {i : Fin t} (hi : Admissible A q W i) : Ready A q (contract M (W i) F) := by
  intro T
  rw [contract_formula,Finset.sum_apply,Finset.smul_sum]
  refine A.sum_mem fun j _ => ?_
  rw [Pi.smul_apply,down_apply]
  by_cases hj : j ∈ T
  · simp [hj]
  rw [ite_eq_right hj,smul_comm _ (W i j)]
  apply hi
  rw [← mul_smul,← Finset.prod_insert hj,smul_comm _ (sign K T j)]
  exact sign_mem A K T j (hf _)

lemma ready_apply {F : Rows t M} (hf : Ready A q F) {S : Finset (Fin t)}
    (hq : ∀ i ∈ S, q i = 1) : F S ∈ A := by
  have he := hf S
  rw [Finset.prod_eq_one hq,one_smul] at he
  exact he

theorem hom_mem {F : Rows t M} (hf : Ready A q F) (S : Finset (Fin t))
    (hq : ∀ i ∈ S, q i = 1) (hw : ∀ i ∈ S, Admissible A q W i) :
    hom W F S ∈ A := by
  induction S using first_induction generalizing F with
  | empty => rw [hom_empty]; exact A.zero_mem
  | cons i S hmin ih =>
    have hc := ready_contract A q W hf (hw i (Finset.mem_insert_self _ _))
    rw [hom_insert W hmin]
    exact A.sub_mem (ready_apply A q hc hq)
      (ih hc (fun _ hj => hq _ (Finset.mem_insert_of_mem hj))
        (fun _ hj => hw _ (Finset.mem_insert_of_mem hj)))

end IsoComm.V19.Compress
