import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Detecting nilpotence by the invariant part of a stable kernel

For a finite group, a stable kernel with no nonzero fixed vector consists
of nilpotents. Apply the orbit polynomial to an element of the kernel.
All coefficients descend to the fixed subring, and the image polynomial
is a pure power.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open Polynomial
open scoped Classical
variable {D E G : Type} [CommRing D] [CommRing E] [Group G] [Fintype G]
    (f : D →+* E) (ν : G → D →+* D)
    (h1 : ∀ y, ν 1 y = y)
    (hm : ∀ g h y, ν (g*h) y = ν g (ν h y))
    (hs : ∀ y, f y = 0 → ∀ g, f (ν g y) = 0)
    (hi : ∀ y, f y = 0 → (∀ g, ν g y = y) → y = 0)

include h1 hm hs hi in
theorem nilpotent {x : D} (hx : f x = 0) : IsNilpotent x := by
  let P : D[X] := ∏ g, (X - C (ν g x))
  have hp : P.map f = X ^ Fintype.card G := by
    simp [P,Polynomial.map_prod,hs x hx]
  have hv (g : G) : P.map (ν g) = P := by
    simp only [P,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,← hm]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun i => X - C (ν i x))
  have he : P = X ^ Fintype.card G := by
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    apply hi
    · rw [← coeff_map,Polynomial.map_sub,hp,Polynomial.map_pow,map_X,sub_self,coeff_zero]
    · intro g
      rw [← coeff_map,Polynomial.map_sub,hv,Polynomial.map_pow,map_X]
  refine ⟨Fintype.card G,?_⟩
  rw [← eval_X_pow,← he]
  simp only [P,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp [h1])

end IsoComm.V19.Hilb.Symmetric
