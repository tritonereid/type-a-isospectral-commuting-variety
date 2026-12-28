import Proof.V19CxBase
import Proof.Cov
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Separating the remaining inputs of one multidegree-one summand

The inactive factors select distinct vectors eⱼ. A bijection extends
this injection by numbering all remaining inputs. Any permutation on
all m letters is then given uniquely by the injection together with a
permutation of the remaining d linear inputs.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov

abbrev Choice (D : Finset (Fin m)) := ↥Dᶜ ↪ Fin m
abbrev Slots (D : Finset (Fin m)) := Fin D.card ⊕ ↥Dᶜ

lemma compl_card (D : Finset (Fin m)) : m - Dᶜ.card = D.card := by
  have h : D.card ≤ m := by simpa using D.card_le_univ
  rw [Finset.card_compl,Fintype.card_fin,Nat.sub_sub_self h]

/-- The complement of the selected standard basis indices has size d. -/
lemma residual_card (e : Choice D) : Fintype.card (↥(Set.range e)ᶜ) = D.card := by
  rw [Fintype.card_compl_set,Fintype.card_fin,← Fintype.card_congr e.toEquivRange,
    Fintype.card_coe,compl_card]

def inputs (e : Choice D) : Slots D ≃ Fin m :=
  let u : Fin D.card ≃ ↥(Set.range e)ᶜ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,residual_card])
  (Equiv.sumCongr u e.toEquivRange).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range e)))

@[simp] lemma inputs_free (e : Choice D) (k : ↥Dᶜ) : inputs e (.inr k) = e k := rfl

def freeChoice (D : Finset (Fin m)) : Choice D := ⟨Subtype.val,Subtype.val_injective⟩

def outputs (D : Finset (Fin m)) : Slots D ≃ Fin m := inputs (freeChoice D)

@[simp] lemma outputs_free (k : ↥Dᶜ) : outputs D (.inr k) = k.val := rfl

lemma outputs_active (k : Fin D.card) : outputs D (.inl k) ∈ D := by
  by_contra h
  let j : ↥Dᶜ := ⟨_,Finset.mem_compl.mpr h⟩
  have he : outputs D (.inl k) = outputs D (.inr j) := rfl
  exact Sum.inl_ne_inr ((outputs D).injective he)

def complete (e : Choice D) (σ : Orderings D.card) : Orderings m :=
  (inputs e).symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans (outputs D))

@[simp] lemma complete_active (e : Choice D) (σ : Orderings D.card) (i : Fin D.card) :
    complete e σ (inputs e (.inl i)) = outputs D (.inl (σ i)) := by
  unfold complete
  simp

@[simp] lemma complete_free (e : Choice D) (σ : Orderings D.card) (k : ↥Dᶜ) :
    complete e σ (e k) = k.val := by
  change complete e σ (inputs e (.inr k)) = k.val
  unfold complete
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma complete_injective : Function.Injective
    (fun p : Choice D × Orderings D.card => complete p.1 p.2) := by
  rintro ⟨e,σ⟩ ⟨e',τ⟩ h
  change complete e σ = complete e' τ at h
  have he : e = e' := by
    ext k : 1
    apply (complete e σ).injective
    rw [complete_free,h,complete_free]
  subst e'
  have hp : σ = τ := by
    ext i : 1
    apply Sum.inl.inj (β := ↥Dᶜ)
    apply (outputs D).injective
    rw [← complete_active e σ,← complete_active e τ,h]
  rw [hp]

lemma complete_surjective (D : Finset (Fin m)) (π : Orderings m) :
    ∃ (e : Choice D) (σ : Orderings D.card), complete e σ = π := by
  have h : Function.Bijective
      (fun p : Choice D × Orderings D.card => complete p.1 p.2) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨complete_injective,?_⟩
    rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_perm,Fintype.card_perm,
      Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,mul_comm]
    have hle : Dᶜ.card ≤ m := by simpa using Dᶜ.card_le_univ
    simpa only [compl_card] using Nat.factorial_mul_descFactorial hle
  obtain ⟨⟨e,σ⟩,he⟩ := h.2 π
  exact ⟨e,σ,he⟩

end IsoComm.V19.Cx
