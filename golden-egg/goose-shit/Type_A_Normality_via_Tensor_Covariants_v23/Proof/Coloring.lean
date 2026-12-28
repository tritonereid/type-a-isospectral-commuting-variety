import Proof.Binary
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Basic

/-!
# Ordering the tensor matchings

Given the input and output words, match equal letters from left to right.
Equivalently the input word is a proper colouring of the inversion graph
of the matching. This matching is lexicographically first among those
with the same two words.
-/

noncomputable section
open Equiv
namespace IsoComm.Coloring
variable {m : ℕ} {α : Type*} {β γ : Perm (Fin m)} {f v : Fin m → α}

def Proper (β : Perm (Fin m)) (f : Fin m → α) : Prop :=
  ∀ a b, Binary.Inverted β a b → f a ≠ f b

def key (β : Perm (Fin m)) := toLex (β : Fin m → Fin m)

theorem key_injective : Function.Injective (key (m := m)) :=
  fun _ _ h => Equiv.ext fun i => congrArg (fun z : Lex (Fin m → Fin m) => ofLex z i) h

def targets (β : Perm (Fin m)) (f : Fin m → α) : Fin m → α := f ∘ β.symm

@[simp] lemma targets_beta (β : Perm (Fin m)) (f : Fin m → α) (i : Fin m) :
    targets β f (β i) = f i := by simp [targets]

lemma targets_iff : targets β f = v ↔ ∀ i, v (β i) = f i := by
  constructor
  · rintro rfl; exact targets_beta β f
  · intro h; funext j; exact (h (β.symm j)).symm.trans (by simp)

theorem Proper.minimal (h : Proper β f) (he : targets γ f = targets β f) :
    key β ≤ key γ := by
  by_contra! hl
  obtain ⟨a,hpre,ha⟩ : ∃ a, (∀ b < a, γ b = β b) ∧ γ a < β a := hl
  obtain ⟨b,hb⟩ := β.surjective (γ a)
  have hab : a < b := by
    rcases lt_trichotomy a b with hb'|hb'|hb'
    · exact hb'
    · subst b; exact (ha.ne hb.symm).elim
    exact (hb'.ne (γ.injective ((hpre b hb').trans hb))).elim
  have hfa : targets β f (γ a) = f a := (targets_iff.mp he) a
  rw [← hb,targets_beta] at hfa
  exact h _ _ ⟨hab,hb.trans_lt ha⟩ hfa.symm

theorem proper_of_minimal (h : ∀ γ, targets γ f = targets β f → key β ≤ key γ) :
    Proper β f := by
  intro i j hij hcolor
  let γ := β * swap i j
  have he : targets γ f = targets β f := by
    apply targets_iff.mpr
    intro k
    rw [show γ k = β (swap i j k) from rfl,targets_beta]
    by_cases hki : k = i
    · subst k; rwa [swap_apply_left,eq_comm]
    by_cases hkj : k = j
    · subst k; rwa [swap_apply_right]
    rw [swap_apply_of_ne_of_ne hki hkj]
  apply (h γ he).not_gt
  refine ⟨i,?_,?_⟩
  · intro k hk
    change β (swap i j k) = β k
    rw [swap_apply_of_ne_of_ne hk.ne (hk.trans hij.1).ne]
  · change β (swap i j i) < β i
    rw [swap_apply_left]
    exact hij.2

theorem exists_proper (h : ∃ β : Perm (Fin m), targets β f = v) :
    ∃ β : Perm (Fin m), Proper β f ∧ targets β f = v := by
  classical
  let S := Finset.univ.filter (fun β => targets β f = v)
  have hs : S.Nonempty := by simpa [S,Finset.Nonempty] using h
  obtain ⟨β,hβ,hmin⟩ := S.exists_min_image key hs
  have ht := (Finset.mem_filter.mp hβ).2
  exact ⟨β,proper_of_minimal (fun γ he => hmin γ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans ht⟩)),ht⟩

theorem Proper.not_matching (h : Proper β f) (hlt : key γ < key β) :
    targets γ f ≠ targets β f := fun he => hlt.not_ge (h.minimal he)

end IsoComm.Coloring
