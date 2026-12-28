import Proof.V24TautEarlier

/-!
# Single-face extraction

A vertical cycle that restricts to zero after adding any new mark
defines a closed atom of the total complex. This extracts its primitive
or its polygraph representative before removing the multiplier.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx V19.Cech.Direct CategoryTheory
variable {A : Type} [CommRing A] {m t i j : ℕ}
  {X : Square A m t} {Y : Cube A m}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Square
variable (X)

def put (D : Cell m i) (j : ℕ) (x : (X.cols D.val).Term (j+1)) :
    X.block i j := fun S => Pi.single D (x S)

lemma put_same (D : Cell m i) (x : (X.cols D.val).Term (j+1)) (S : Cell t (j+1)) :
    X.put D j x S D = x S := Pi.single_eq_same _ _

lemma put_ne {D E : Cell m i} (h : E ≠ D) (x : (X.cols D.val).Term (j+1))
    (S : Cell t (j+1)) : X.put D j x S E = 0 := Pi.single_eq_of_ne h _

lemma read_put (D : Cell m i) (x : (X.cols D.val).Term (j+1)) :
    X.read D j (X.put D j x) = x := funext fun S => X.put_same D x S

lemma put_closed (D : Cell m i) {x : (X.cols D.val).Term (j+1)}
    (hx : (X.cols D.val).d (j+1) x = 0) : X.grid.v i j (X.put D j x) = 0 := by
  apply X.by_read
  intro E
  rw [read_v,map_zero]
  by_cases h : E = D
  · subst E
    rw [read_put,hx,smul_zero]
  have hz : X.read E j (X.put D j x) = 0 := funext fun S => X.put_ne h x S
  rw [hz,map_zero,smul_zero]

def Isolated (D : Finset (Fin m)) (x : (X.cols D).Term (j+1)) : Prop :=
  ∀ (S : Cell t (j+1)) (E : Finset (Fin m)) (h : D ⊆ E),
    D ≠ E → (X.rows S.val).map h (x S) = 0

lemma put_horizontal (D : Cell m i) {x : (X.cols D.val).Term (j+1)}
    (hx : X.Isolated D.val x) : X.grid.h i j (X.put D j x) = 0 := by
  funext S E
  change (X.rows S.val).d i (X.put D j x S) E = 0
  rw [Cube.d_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : without E k = D
  · subst D
    rw [put_same,hx S _ _ (by
      intro h
      have he := congrArg Finset.card h
      rw [(without E k).property,E.property] at he
      omega),smul_zero]
  rw [put_ne _ e,map_zero,smul_zero]

end Square

namespace Columns
variable (c : Columns X Y) (hf : QuasiIso c.inclusion)
include hf

lemma isolated_bottom (D : Finset (Fin m))
    (ih : ∀ E : Finset (Fin m), E.card < D.card → c.Acyclic E)
    (x : (X.cols D).Term 1) (hx : (X.cols D).d 1 x = 0) (hs : X.Isolated D x) :
    ∃ p, c.pull D p = x := by
  let d : Cell m D.card := ⟨D,rfl⟩
  obtain ⟨p,hp⟩ := c.bottom hf (c.pre_exact ih) (c.pre_ker ih)
    (X.put d 0 x) (X.put_horizontal d hs) (X.put_closed d hx)
  exact ⟨p d,(congrArg (X.read d 0) hp).trans (X.read_put d x)⟩

lemma isolated_positive (D : Finset (Fin m))
    (ih : ∀ E : Finset (Fin m), E.card < D.card → c.Acyclic E)
    (x : (X.cols D).Term (j+2)) (hx : (X.cols D).d (j+2) x = 0) (hs : X.Isolated D x) :
    ∃ y, (X.cols D).d (j+1) y = x := by
  let d : Cell m D.card := ⟨D,rfl⟩
  obtain ⟨p,hp⟩ := c.positive hf (c.pre_exact ih)
    (X.put d (j+1) x) (X.put_horizontal d hs) (X.put_closed d hx)
  refine ⟨(-1 : A) ^ D.card • X.read d j p,?_⟩
  rw [map_smul]
  exact (X.read_v (j := j) d p).symm.trans
    ((congrArg (X.read d (j+1)) hp).trans (X.read_put d x))

end Columns
end IsoComm.V23.Taut
