import Proof.Polygraph
import Proof.BinaryMatrix

/-!
# Local tests on two colours

If one target point approaches another, a term of order d contains at
most d indicators of which inputs change. On any fibre obtained by fixing
the other inputs, its coefficient is the restriction of a polynomial of
degree at most d on the binary cube.
-/

noncomputable section
namespace IsoComm.Coloring
open Equiv BooleanSlice

variable {m n k : ℕ}

def mark (S : Finset (Fin k)) (w : Bin k) : ℂ :=
  ∏ i ∈ S, if w i then (1 : ℂ) else 0

def low (k d : ℕ) : Submodule ℂ (Bin k → ℂ) :=
  Submodule.span ℂ {P | ∃ S : Finset (Fin k), S.card ≤ d ∧ P = mark S}

lemma mark_mem {S : Finset (Fin k)} {d : ℕ} (h : S.card ≤ d) : mark S ∈ low k d :=
  Submodule.subset_span ⟨S,h,rfl⟩

structure Patch (e : Fin k ↪o Fin m) (i j : Fin n) (G : Bin k → Fin m → Fin n) : Prop where
  inside : ∀ w t, G w (e t) = bit i j (w t)
  outside : ∀ t, t ∉ Set.range e → ∀ w w', G w t = G w' t
  away : ∀ t, t ∉ Set.range e → ∀ w, G w t ≠ i ∧ G w t ≠ j

def Compatible (β : Perm (Fin m)) (F : Family n m) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ (k : ℕ) (e : Fin k ↪o Fin m) (G : Bin k → Fin m → Fin n),
    Patch e i j G → ∀ (a b : Fin n → ℂ) (u v : ℂ) (d : ℕ),
    ∃ P ∈ low k d, ∀ w, Proper β (G w) →
      (probe i j a b u v (F (G w))).coeff d = P w

def Interpolates (n : ℕ) (β : Perm (Fin m)) : Prop :=
  ∀ F : Family n m, Compatible β F → Polygraph β F

end IsoComm.Coloring
