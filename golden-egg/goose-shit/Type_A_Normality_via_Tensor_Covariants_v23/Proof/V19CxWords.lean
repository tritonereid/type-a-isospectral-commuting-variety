import Proof.V19CxSlots

/-!
# Basis labels for the degree-one inputs and outputs

The active words carry tensor indices. A free label records which
factor still contains eⱼ. Distinct injections give disjoint blocks of
matrix entries.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov

def inputWord (e : Choice D) (s : Word n D.card) : Labels n m :=
  Sum.map s Subtype.val ∘ (inputs e).symm

def outputWord (D : Finset (Fin m)) (r : Word n D.card) : Labels n m :=
  inputWord (freeChoice D) r

@[simp] lemma inputWord_active (e : Choice D) (s : Word n D.card) (i : Fin D.card) :
    inputWord e s (inputs e (.inl i)) = .inl (s i) := by
  simp [inputWord]

@[simp] lemma inputWord_free (e : Choice D) (s : Word n D.card) (k : ↥Dᶜ) :
    inputWord e s (e k) = .inr k.val := by
  change inputWord e s (inputs e (.inr k)) = _
  simp only [inputWord,Function.comp_apply,Equiv.symm_apply_apply,Sum.map_inr]

@[simp] lemma outputWord_active (r : Word n D.card) (i : Fin D.card) :
    outputWord D r (outputs D (.inl i)) = .inl (r i) :=
  inputWord_active _ _ _

@[simp] lemma outputWord_free (r : Word n D.card) (k : ↥Dᶜ) :
    outputWord D r k.val = .inr k.val := inputWord_free (freeChoice D) r k

lemma inputWord_eq_free {e : Choice D} {s : Word n D.card} (j : Fin m) (k : ↥Dᶜ)
    (h : inputWord e s j = .inr k.val) : j = e k := by
  obtain ⟨i,rfl⟩ := (inputs e).surjective j
  cases i with
  | inl i => simp at h
  | inr l =>
    rw [inputs_free,inputWord_free] at h
    rw [inputs_free,Subtype.ext (Sum.inr.inj h)]

theorem inputWord_inj {e e' : Choice D} {s s' : Word n D.card} :
    inputWord e s = inputWord e' s' ↔ e = e' ∧ s = s' := by
  constructor
  · intro h
    have he : e = e' := by
      ext k : 1
      exact inputWord_eq_free _ k (s := s') (by rw [← h,inputWord_free])
    subst e'
    refine ⟨rfl,?_⟩
    funext i
    apply Sum.inl.inj (β := Fin m)
    rw [← inputWord_active e s,← inputWord_active e s',h]
  · rintro ⟨rfl,rfl⟩
    rfl

theorem outputWord_valid (D : Finset (Fin m)) (r : Word n D.card) :
    Valid D (outputWord D r) := by
  constructor
  · intro k hk
    obtain ⟨i,rfl⟩ := (outputs D).surjective k
    cases i with
    | inl i => exact ⟨r i,outputWord_active _ _⟩
    | inr l => exact (Finset.mem_compl.mp l.property hk).elim
  · intro k hk
    exact outputWord_free r ⟨k,Finset.mem_compl.mpr hk⟩

lemma Valid.outputWord_exists {c : Labels n m} (hc : Valid D c) :
    ∃ r : Word n D.card, outputWord D r = c := by
  choose r hr using fun i => hc.active _ (outputs_active (D := D) i)
  refine ⟨r,?_⟩
  funext k
  obtain ⟨i,rfl⟩ := (outputs D).surjective k
  cases i with
  | inl i => rw [outputWord_active,hr]
  | inr k => rw [outputs_free,outputWord_free,hc.free _ (Finset.mem_compl.mp k.property)]

lemma outputWord_complete (e : Choice D) (r : Word n D.card) (σ : Orderings D.card) :
    outputWord D r ∘ complete e σ = inputWord e (r ∘ σ) := by
  funext j
  obtain ⟨i,rfl⟩ := (inputs e).surjective j
  cases i <;> simp

theorem inputWord_iff {e e' : Choice D} {r s : Word n D.card} {σ : Orderings D.card} :
    inputWord e s = outputWord D r ∘ complete e' σ ↔ e = e' ∧ s = r ∘ σ := by
  rw [outputWord_complete,inputWord_inj]

theorem rel_iff_words {F : Raw n m} :
    F ∈ rel n D ↔ ∀ (e : Choice D) (r s : Word n D.card),
      entry (outputWord D r) (inputWord e s) F = 0 := by
  constructor
  · exact fun h _ r _ => mem_rel.mp h _ (outputWord_valid D r) _
  · intro h c hc t
    obtain ⟨r,rfl⟩ := hc.outputWord_exists
    by_cases he : ∃ π : Orderings m, t = outputWord D r ∘ π
    · obtain ⟨π,rfl⟩ := he
      obtain ⟨e,σ,rfl⟩ := complete_surjective D π
      rw [outputWord_complete]
      exact h _ _ _
    · exact Finset.sum_eq_zero fun π _ => ite_eq_right (fun e => he ⟨π,e⟩)

end IsoComm.V19.Cx
