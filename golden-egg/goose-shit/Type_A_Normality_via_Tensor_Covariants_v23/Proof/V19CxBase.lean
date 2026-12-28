import Proof.Polygraph
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The coefficient table of a face of the evaluation cube

The output slots of cohomological degree one form a set D. On diagonal
matrices an output is labelled by an eigenvalue for k ∈ D and by the free
coordinate pₖ otherwise. A permutation σ sends input j to output σ j.
Consequently its matrix entry at output and input label words c,t equals
the restriction of its coefficient if t = c ∘ σ, and is zero otherwise.

We use the corresponding quotient presentation. The identification with
the multidegree-one invariant tensor space is proved in V19CxDecomp.
The presentation makes every output action ordinary scalar multiplication.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ}

abbrev Orderings (m : ℕ) := Perm (Fin m)
abbrev Label (n m : ℕ) := Fin n ⊕ Fin m
abbrev Labels (n m : ℕ) := Fin m → Label n m
abbrev CoordIndex (n m : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)
abbrev Raw (n m : ℕ) := Orderings m → TestPoly n m

/-- A diagonal summand. Labels on inactive output slots are kept formal. -/
structure Valid (D : Finset (Fin m)) (c : Labels n m) : Prop where
  active : ∀ k ∈ D, ∃ i, c k = .inl i
  free : ∀ k ∉ D, c k = .inr k

def varX : Label n m → CoordIndex n m
  | .inl i => .inl (.inl i)
  | .inr k => .inr (.inl k)

def varY : Label n m → CoordIndex n m
  | .inl i => .inl (.inr i)
  | .inr k => .inr (.inr k)

def repl (c : Labels n m) : CoordIndex n m → CoordIndex n m
  | .inl s => .inl s
  | .inr (.inl k) => varX (c k)
  | .inr (.inr k) => varY (c k)

def ev (c : Labels n m) : TestPoly n m →ₐ[ℂ] TestPoly n m :=
  rename (repl c)

@[simp] lemma ev_X (c : Labels n m) (i : CoordIndex n m) :
    ev c (X i) = X (repl c i) := rename_X _ _

@[simp] lemma ev_C (c : Labels n m) (z : ℂ) : ev c (C z) = C z := rename_C _ _

/-- Value of one matrix coefficient, including all permutations giving
the same input word. -/
def entry (c t : Labels n m) (F : Raw n m) : TestPoly n m :=
  ∑ σ : Orderings m, if t = c ∘ σ then ev c (F σ) else 0

@[simp] lemma entry_zero (c t : Labels n m) : entry c t 0 = 0 := by simp [entry]

lemma entry_add (c t : Labels n m) (F G : Raw n m) :
    entry c t (F + G) = entry c t F + entry c t G := by
  simp only [entry, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split <;> simp

lemma entry_smul (c t : Labels n m) (f : TestPoly n m) (F : Raw n m) :
    entry c t (f • F) = ev c f * entry c t F := by
  simp only [entry, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split <;> simp

@[simp] lemma entry_single (c t : Labels n m) (σ : Orderings m) (f : TestPoly n m) :
    entry c t (Pi.single σ f) = if t = c ∘ σ then ev c f else 0 := by
  unfold entry
  refine (Finset.sum_eq_single σ (fun τ _ h => ?_) (by simp)).trans ?_
  · simp [h]
  · simp

def rel (n : ℕ) (D : Finset (Fin m)) : Submodule (TestPoly n m) (Raw n m) where
  carrier := {F | ∀ c, Valid D c → ∀ t, entry c t F = 0}
  zero_mem' := by intro c _ t; simp
  add_mem' := by
    intro F G hF hG c hc t
    rw [entry_add, hF c hc t, hG c hc t, add_zero]
  smul_mem' := by
    intro f F hF c hc t
    rw [entry_smul, hF c hc t, mul_zero]

lemma mem_rel {D : Finset (Fin m)} {F : Raw n m} :
    F ∈ rel n D ↔ ∀ c, Valid D c → ∀ t, entry c t F = 0 := Iff.rfl

/-- The term for a fixed set D of degree-one factors. -/
abbrev Face (n : ℕ) (D : Finset (Fin m)) := Raw n m ⧸ rel n D

abbrev pack (n : ℕ) (D : Finset (Fin m)) : Raw n m →ₗ[TestPoly n m] Face n D :=
  (rel n D).mkQ

lemma pack_surjective (n : ℕ) (D : Finset (Fin m)) : Function.Surjective (pack n D) :=
  (rel n D).mkQ_surjective

lemma pack_eq_zero {D : Finset (Fin m)} {F : Raw n m} :
    pack n D F = 0 ↔ F ∈ rel n D := Submodule.Quotient.mk_eq_zero _

theorem finite_face (n : ℕ) (D : Finset (Fin m)) :
    Module.Finite (TestPoly n m) (Face n D) := by infer_instance

/-- The scalar ring of the eigenvalues and the remaining, free coordinates. -/
abbrev Free (n : ℕ) (D : Finset (Fin m)) :=
  MvPolynomial (↥Dᶜ ⊕ ↥Dᶜ) (Coeff n)

def incl (n : ℕ) (D : Finset (Fin m)) : Free n D →+* TestPoly n m :=
  eval₂Hom (rename (R := ℂ) Sum.inl).toRingHom
    (fun s => X (.inr (Sum.map Subtype.val Subtype.val s)))

@[simp] lemma incl_C (n : ℕ) (D : Finset (Fin m)) (f : Coeff n) :
    incl n D (C f) = rename Sum.inl f := eval₂Hom_C _ _ _

@[simp] lemma incl_X (n : ℕ) (D : Finset (Fin m)) (s : ↥Dᶜ ⊕ ↥Dᶜ) :
    incl n D (X s) = X (.inr (Sum.map Subtype.val Subtype.val s)) :=
  eval₂_X _ _ _

instance faceModule (n : ℕ) (D : Finset (Fin m)) : Module (Free n D) (Face n D) :=
  Module.compHom _ (incl n D)

lemma free_smul {D : Finset (Fin m)} (f : Free n D) (x : Face n D) :
    f • x = incl n D f • x := rfl

end IsoComm.V19.Cx
