import Proof.V23DirectTotal

/-!
# Eliminating columns of a cocycle

In the highest nonzero column the equation on the differential reduces to
the horizontal cocycle condition. Exactness supplies a primitive there.
Subtracting its total coboundary reduces the width by one.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct.Grid
open CategoryTheory
variable {R : Type} [CommRing R] {B : Grid R} {n i j : ℕ}
set_option maxHeartbeats 400000

def Width (B : Grid R) {n : ℕ} (x : B.Term n) (k : ℕ) : Prop :=
  ∀ i j (e : PLift (i+j=n)), k < i → x i j e = 0

lemma width_self (x : B.Term n) : B.Width x n := by
  intro i j e h
  have := e.down
  omega

lemma top_entry {x : B.Term n} (hx : B.Width x i) (e : PLift (i+1+j=n+1)) :
    B.d n x (i+1) j e = B.h i j (x i j ⟨by have := e.down; omega⟩) := by
  cases j with
  | zero => rw [d_top]
  | succ j => rw [d_mid,hx (i+1) j _ (by omega),map_zero,add_zero]

lemma Width.d {x : B.Term n} (hx : B.Width x i) : B.Width (B.d n x) (i+1) := by
  intro a b e h
  cases a with
  | zero => omega
  | succ a =>
    have h' : B.Width x a := fun p q t hp => hx p q t (by omega)
    rw [top_entry h',hx a b _ (by omega),map_zero]

def spike (B : Grid R) (n i j : ℕ) (z : B.X i j) : B.Term n :=
  fun p q _ => if hp : i=p then if hq : j=q then hp ▸ hq ▸ z else 0 else 0

lemma spike_here (z : B.X i j) (e : PLift (i+j=n)) : B.spike n i j z i j e = z := by
  simp [spike]

lemma spike_width (z : B.X i j) : B.Width (B.spike n i j z) i := by
  intro a b e h
  simp [spike,show i ≠ a by omega]

lemma highest_cycle {x : B.Term n} (hx : B.Width x i) (hd : B.Width (B.d n x) 0)
    (e : PLift (i+j=n)) : B.h i j (x i j e) = 0 := by
  have h := hd (i+1) j ⟨by have := e.down; omega⟩ (by omega)
  rw [top_entry hx] at h
  exact h

def RowExact (B : Grid R) : Prop :=
  ∀ i j (x : B.X (i+1) j), B.h (i+1) j x = 0 → ∃ z, B.h i j z = x

lemma lower_one (h : B.RowExact) {x : B.Term (n+1)}
    (hx : B.Width x (i+1)) (hd : B.Width (B.d (n+1) x) 0) (hi : i+1 ≤ n+1) :
    ∃ z : B.Term n, B.Width (x - B.d n z) i := by
  let j := n-i
  have e : i+1+j=n+1 := by unfold j; omega
  obtain ⟨z,hz⟩ := h (i) j _ (highest_cycle hx hd ⟨e⟩)
  refine ⟨B.spike n i j z,?_⟩
  intro a b p ha
  have hp := p.down
  change x a b p - B.d n (B.spike n i j z) a b p = 0
  have hw := spike_width (n:=n) z
  by_cases he : i+1 = a
  · subst a
    obtain rfl : b = j := by omega
    rw [top_entry hw,spike_here,hz,sub_self]
  · rw [hx a b p (by omega),hw.d a b p (by omega),sub_self]

lemma lower (h : B.RowExact) {x : B.Term (n+1)} (hd : B.Width (B.d (n+1) x) 0) :
    ∃ z : B.Term n, B.Width (x - B.d n z) 0 := by
  suffices aux : ∀ k, k ≤ n+1 → ∀ y : B.Term (n+1),
      B.Width (B.d (n+1) y) 0 → B.Width y k → ∃ z : B.Term n, B.Width (y - B.d n z) 0 from
    aux (n+1) le_rfl x hd (width_self x)
  intro k
  induction k with
  | zero =>
    intro _ y _ hy
    exact ⟨0,by rwa [map_zero,sub_zero]⟩
  | succ k ih =>
    intro hk y hdy hy
    obtain ⟨z,hz⟩ := lower_one h hy hdy hk
    obtain ⟨w,hw⟩ := ih (by omega) _ (by rw [map_sub,B.square,sub_zero]; exact hdy) hz
    exact ⟨z+w,by rwa [map_add,← sub_sub]⟩

end IsoComm.V19.Cech.Direct.Grid
