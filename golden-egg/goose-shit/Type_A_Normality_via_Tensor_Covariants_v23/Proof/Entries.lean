import Proof.FirstTop
import Proof.Jet

/-!
# Polynomial entries and leading matchings of a tensor covariant
-/
noncomputable section
namespace IsoComm.Coloring
open Equiv Cov Diag MvPolynomial Chart.Row
variable {n m : ℕ}

abbrev Entries (n m : ℕ) := Word n m → Word n m → Coeff n

def Represents (T : TensorCov n m) (F : Entries n m) : Prop :=
  ∀ r s (p : Param n), eval (Sum.elim p.2.1 p.2.2) (F r s) = view p T r s

lemma base_coeff {f : Param n → ℂ} (h : Base f) :
    ∃ P : Coeff n, ∀ p : Param n, eval (Sum.elim p.2.1 p.2.2) P = f p := by
  induction h with
  | const c => exact ⟨C c,fun _ => eval_C _⟩
  | first i => exact ⟨X (.inl i),fun _ => eval_X _⟩
  | second i => exact ⟨X (.inr i),fun _ => eval_X _⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    exact ⟨P+Q,fun p => by rw [map_add,hP,hQ]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    exact ⟨P*Q,fun p => by rw [map_mul,hP,hQ]⟩

theorem exists_entries (T : TensorCov n m) : ∃ F : Entries n m, Represents T F := by
  choose F hF using fun r s => base_coeff (base_specialization (T.val r s))
  exact ⟨F,hF⟩

theorem Represents.zero {T : TensorCov n m} {F : Entries n m} (hF : Represents T F)
    (r s : Word n m) (hz : ∀ p, view p T r s = 0) : F r s = 0 := by
  apply MvPolynomial.funext
  intro z
  let p : Param n := (1,fun i => z (.inl i),fun i => z (.inr i))
  have he : z = Sum.elim p.2.1 p.2.2 := by funext a; cases a <;> rfl
  rw [he,hF r s p,hz,map_zero]

theorem matching (T : TensorCov n m) (p : Param n) (r s : Word n m)
    (hne : view p T r s ≠ 0) : ∃ β : Perm (Fin m), Proper β s ∧ targets β s = r := by
  have hc (i : Fin n) : Fintype.card {a // s a = i} = Fintype.card {b // r b = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact (same_weight T p r s hne i).symm
  let e (i : Fin n) := Fintype.equivOfCardEq (hc i)
  exact exists_proper ⟨ofFiberEquiv e,targets_iff.mpr (ofFiberEquiv_map e)⟩

def Vanishes (T : TensorCov n m) (β : Perm (Fin m)) : Prop :=
  ∀ w, Proper β w → ∀ p, view p T (targets β w) w = 0

theorem zero_of_vanishes (T : TensorCov n m) (h : ∀ β, Vanishes T β) : T = 0 := by
  apply view_injective
  intro p
  have hh : view p (0 : TensorCov n m) = 0 :=
    map_zero (atPoint p).mapMatrix
  rw [hh]
  refine Matrix.ext fun r s => ?_
  rw [Matrix.zero_apply]
  by_contra hn
  obtain ⟨β,hβ,rfl⟩ := matching T p r s hn
  exact hn (h β s hβ p)

end IsoComm.Coloring
