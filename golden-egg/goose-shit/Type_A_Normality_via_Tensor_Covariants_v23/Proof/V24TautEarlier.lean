import Proof.V24TautBlock

/-!
# From facewise exactness to the left-hand columns of the square
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx V19.Cech.Direct IsoComm.V23.Taut.Bicomplex CategoryTheory HomologicalComplex Descent
variable {A : Type} [CommRing A] {m t i j : ℕ}
  {X : Square A m t} {Y : Cube A m}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma twice {N : Type} [AddCommGroup N] [Module A N] (i : ℕ) (x : N) :
    (-1:A) ^ i • ((-1:A) ^ i • x) = x := by
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

namespace Square
variable (X)

def read (D : Cell m i) (j : ℕ) :
    X.block i j →ₗ[A] (X.cols D.val).Term (j+1) where
  toFun x S := x S D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma read_v (D : Cell m i) (x : X.block i j) :
    X.read D (j+1) (X.grid.v i j x) =
      (-1 : A) ^ i • (X.cols D.val).d (j+1) (X.read D j x) :=
  funext fun S => X.v_col i j x D S

lemma read_closed {x : X.block i j} (hx : X.grid.v i j x = 0) (D : Cell m i) :
    (X.cols D.val).d (j+1) (X.read D j x) = 0 := by
  rw [← twice (A := A) i ((X.cols D.val).d (j+1) _),← read_v,hx,map_zero,smul_zero]

lemma by_read {x y : X.block i j} (h : ∀ D : Cell m i, X.read D j x = X.read D j y) :
    x = y := funext fun S => funext fun D => congrFun (h D) S

end Square

namespace Columns
variable (c : Columns X Y)

/-- The augmented Čech complex at a single marked face. -/
structure Acyclic (D : Finset (Fin m)) : Prop where
  kernel : ∀ x, (X.cols D).d 1 x = 0 → ∃ p, c.pull D p = x
  positive : ∀ j x, (X.cols D).d (j+2) x = 0 → ∃ y, (X.cols D).d (j+1) y = x

lemma lift_read (D : Cell m i) (x : Y.Term i) :
    X.read D 0 (c.lift i x) = c.pull D.val (x D) := rfl

lemma pre_exact (ih : ∀ D : Finset (Fin m), D.card < i → c.Acyclic D) : Earlier X.grid i := by
  intro a ha b x
  constructor
  · intro hx
    have H (D : Cell m a) := (ih D.val (by rw [D.property]; exact ha)).positive b _
      (X.read_closed hx D)
    choose y hy using H
    let z : X.block a b := fun S D => y D S
    refine ⟨(-1:A)^a • z,?_⟩
    apply X.by_read
    intro D
    rw [Square.read_v,map_smul,map_smul,twice]
    exact hy D
  · rintro ⟨x,rfl⟩
    exact X.grid.vv a b x

lemma pre_ker (ih : ∀ D : Finset (Fin m), D.card < i → c.Acyclic D) :
    ∀ a, a < i → Function.Exact (c.lift a) (X.grid.v a 0) := by
  intro a ha x
  constructor
  · intro hx
    have H (D : Cell m a) := (ih D.val (by rw [D.property]; exact ha)).kernel _
      (X.read_closed hx D)
    choose y hy using H
    exact ⟨y,X.by_read (fun D => hy D)⟩
  · rintro ⟨x,rfl⟩
    exact c.lift_closed a x

end Columns
end IsoComm.V23.Taut
