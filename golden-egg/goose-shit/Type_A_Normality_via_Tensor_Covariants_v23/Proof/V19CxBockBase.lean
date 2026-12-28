import Proof.V19DepthTensor
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Reduction of an augmented complex along a regular sequence
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def red (L : List R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M :=
  Ideal.ofList L • (⊤ : Submodule R M)

@[simp] lemma red_nil : red ([] : List R) M = ⊥ := by simp [red]

lemma map_red (f : M →ₗ[R] N) {L : List R} {x : M} (hx : x ∈ red L M) :
    f x ∈ red L N :=
  Submodule.smul_top_le_comap_smul_top (Ideal.ofList L) f hx

lemma mem_red_append (L : List R) (z : R) (x : M) :
    x ∈ red (L ++ [z]) M ↔ ∃ u, x - z • u ∈ red L M := by
  rw [red,Ideal.ofList_append,sup_comm,
    Ideal.ofList_singleton,← Ideal.ofList_cons,Ideal.ofList_cons_smul]
  simp only [Submodule.mem_sup,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,y,hy,rfl⟩
    exact ⟨u,by simpa [red] using hy⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,⟨u,rfl⟩,_,hu,add_sub_cancel _ _⟩

lemma red_append (L : List R) (z : R) : red L M ≤ red (L ++ [z]) M := by
  intro x hx
  exact (mem_red_append _ _ _).mpr ⟨0,by simpa using hx⟩

lemma cancel_red {L : List R} {z : R} (h : IsWeaklyRegular M (L ++ [z]))
    {x : M} (hx : z • x ∈ red L M) : x ∈ red L M :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
    ((isWeaklyRegular_singleton_iff _ _).mp ((isWeaklyRegular_append_iff M L [z]).mp h).2) x hx

structure Diagram (R : Type) [CommRing R] where
  A : ℕ → Type
  [add : ∀ a, AddCommGroup (A a)]
  [mod : ∀ a, Module R (A a)]
  d : ∀ a, A a →ₗ[R] A (a+1)
  dd : ∀ a x, d (a+1) (d a x) = 0

attribute [instance] Diagram.add Diagram.mod

namespace Diagram
variable (D : Diagram R)

def Cycle (L : List R) (a : ℕ) (x : D.A (a+1)) : Prop := D.d (a+1) x ∈ red L _
def Bound (L : List R) (a : ℕ) (x : D.A (a+1)) : Prop := ∃ y, x - D.d a y ∈ red L _
def Exact (L : List R) (a : ℕ) : Prop := ∀ x, D.Cycle L a x → D.Bound L a x
def Obstruction (P : Ideal R) (L : List R) (a : ℕ) : Prop :=
  ∃ x, D.Cycle L a x ∧ ¬ D.Bound L a x ∧ ∀ z ∈ P, D.Bound L a (z • x)
def Reg (L : List R) : Prop := ∀ a, IsWeaklyRegular (D.A (a+1)) L

@[simp] lemma cycle_nil (a : ℕ) (x : D.A (a+1)) :
    D.Cycle [] a x ↔ D.d (a+1) x = 0 := by simp [Cycle]

@[simp] lemma bound_nil (a : ℕ) (x : D.A (a+1)) :
    D.Bound [] a x ↔ ∃ y, D.d a y = x := by
  simp only [Bound, red_nil, Submodule.mem_bot, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

end Diagram

end IsoComm.V19.Bock

