import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Binary colourings of permutation inversion graphs

The initial positions of the connected components are exactly the cuts
before which no inversion crosses. The two possible orientations on each
component are recorded by its colour at that initial position.
-/

namespace IsoComm.Binary

open Equiv

variable {m : ℕ}

def Inverted (β : Perm (Fin m)) (a b : Fin m) : Prop :=
  a < b ∧ β b < β a

def Avoids (β : Perm (Fin m)) : Prop :=
  ∀ a b c, Inverted β a b → Inverted β b c → False

def Proper (β : Perm (Fin m)) (f : Fin m → Bool) : Prop :=
  ∀ a b, Inverted β a b → f a ≠ f b

instance (β : Perm (Fin m)) (a b : Fin m) : Decidable (Inverted β a b) :=
  inferInstanceAs (Decidable (a < b ∧ β b < β a))

instance (β : Perm (Fin m)) : Decidable (Avoids β) :=
  inferInstanceAs (Decidable (∀ a b c, Inverted β a b → Inverted β b c → False))

instance (β : Perm (Fin m)) (f : Fin m → Bool) : Decidable (Proper β f) :=
  inferInstanceAs (Decidable (∀ a b, Inverted β a b → f a ≠ f b))

def components (β : Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∀ a b, a < i → i ≤ b → ¬ Inverted β a b

@[simp] lemma mem_components {β : Perm (Fin m)} {i : Fin m} :
    i ∈ components β ↔ ∀ a b, a < i → i ≤ b → ¬ Inverted β a b := by
  simp [components]

theorem Proper.avoids {β : Perm (Fin m)} {f : Fin m → Bool} (h : Proper β f) :
    Avoids β := by
  intro a b c hab hbc
  have ha := h a b hab
  have hb := h b c hbc
  have hc := h a c ⟨hab.1.trans hbc.1,hbc.2.trans hab.2⟩
  cases h₁ : f a <;> cases h₂ : f b <;> cases h₃ : f c <;> simp_all

end IsoComm.Binary
