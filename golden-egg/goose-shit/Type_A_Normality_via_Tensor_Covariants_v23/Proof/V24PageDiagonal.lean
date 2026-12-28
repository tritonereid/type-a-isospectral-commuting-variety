import Proof.V24PageConvergence

/-! # Vanishing diagonals and concentration at a single bidegree -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {m p q a : ℤ} (h : C.Bounded m)

include h in
lemma F_eq (hz : Subsingleton (C.E p a)) : C.F p a = C.F (p+1) a := by
  rw [← C.gr_trivial]
  have := C.zero_of_first hz (m+1)
  exact (C.convergence h (show m < m+1 by omega) p a).symm.subsingleton

include h in
lemma F_eq_interval (hpq : p ≤ q) (hz : ∀ t, p ≤ t → t < q → Subsingleton (C.E t a)) :
    C.F p a = C.F q a := by
  suffices aux : ∀ n : ℕ, p+n ≤ q → C.F p a = C.F (p+n) a by
    simpa only [show p+((q-p).toNat : ℤ) = q by omega] using aux (q-p).toNat (by omega)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega)).trans (C.F_eq h (hz _ (by omega) (by omega)))

include h in
lemma F_bot (hp : 0 ≤ p) (hz : ∀ q, p ≤ q → Subsingleton (C.E q a)) : C.F p a = ⊥ := by
  let t := max p (m+1)
  have ht : p ≤ t := le_max_left _ _
  exact (C.F_eq_interval h ht (fun _ hq _ => hz _ hq)).trans
    (C.separated h (hp.trans ht) (by unfold t; omega) _)

include h in
/-- A vanishing diagonal on the first page gives vanishing on the abutment. -/
theorem vanish (hz : ∀ q, 0 ≤ q → Subsingleton (C.E q a)) : Subsingleton (C.D 0 a) := by
  have he := C.F_bot h le_rfl hz
  rw [C.full le_rfl] at he
  have z (x : C.D 0 a) : x = 0 :=
    Submodule.mem_bot R |>.mp (he ▸ (show x ∈ (⊤ : Submodule R (C.D 0 a)) from Submodule.mem_top))
  exact ⟨fun x y => (z x).trans (z y).symm⟩

/-- Only the column `p` can contribute to total degree `a`. -/
def Concentrated (p a : ℤ) : Prop :=
  ∀ q, 0 ≤ q → q ≠ p → Subsingleton (C.E q a)

variable (hp : 0 ≤ p) (hc : C.Concentrated p a)

include h hp hc in
lemma column_surj : Function.Surjective (C.i 0 p a) := by
  have he := C.F_eq_interval h hp (a:=a) (fun _ hq hq' => hc _ hq (ne_of_lt hq'))
  rw [C.F_of_nonneg hp,C.full le_rfl] at he
  exact LinearMap.range_eq_top.mp he.symm

include h hp hc in
lemma column_top : C.F (p+1) a = ⊥ :=
  C.F_bot h (by omega) fun q hq => hc q (by omega) (by omega)

end Couple
end IsoComm.V23.Page
