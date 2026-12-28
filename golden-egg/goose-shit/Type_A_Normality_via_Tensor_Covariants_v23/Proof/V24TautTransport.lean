import Proof.V24TautToCech

/-!
# Transport of positive Čech exactness without fixing coefficients

Changing the acting ring does not change a signed restriction
differential, provided the face identifications are additive.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 160000

variable {A B : Type} [CommRing A] [CommRing B] {t : ℕ}
  {X : Cube A t} {Y : Cube B t}

def Positive (X : Cube A t) : Prop :=
  ∀ j x, X.d (j+2) x = 0 → ∃ y, X.d (j+1) y = x

structure Faces (X : Cube A t) (Y : Cube B t) where
  app : ∀ S : Finset (Fin t), S.Nonempty → X.obj S ≃+ Y.obj S
  natural : ∀ {S T} (hS : S.Nonempty) (h : S ⊆ T) x,
    app T (hS.mono h) (X.map h x) = Y.map h (app S hS x)

namespace Faces

lemma NE {d : ℕ} (S : Cell t (d+1)) : S.val.Nonempty :=
  Finset.card_pos.mp (S.property.symm ▸ Nat.succ_pos d)

variable (e : Faces X Y)

def degree (d : ℕ) : X.Term (d+1) ≃+ Y.Term (d+1) where
  toFun x S := e.app S.val (NE S) (x S)
  invFun y S := (e.app S.val (NE S)).symm (y S)
  left_inv _ := funext fun S => (e.app S.val (NE S)).symm_apply_apply _
  right_inv _ := funext fun S => (e.app S.val (NE S)).apply_symm_apply _
  map_add' _ _ := funext fun S => map_add (e.app S.val (NE S)) _ _

lemma degree_apply {d : ℕ} (x : X.Term (d+1)) (S : Cell t (d+1)) :
    e.degree d x S = e.app S.val (NE S) (x S) := rfl

private lemma sign_equiv {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module A P] [Module B Q] (f : P ≃+ Q) (x : P) (d : ℕ) :
    f ((-1 : A) ^ d • x) = (-1 : B) ^ d • f x := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,neg_one_smul,
      neg_one_smul,map_neg,ih]

lemma comm (d : ℕ) (x : X.Term (d+1)) :
    e.degree (d+1) (X.d (d+1) x) = Y.d (d+1) (e.degree d x) := by
  funext S
  rw [degree_apply,Cube.d_apply,Cube.d_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [degree_apply,sign,sign,sign_equiv (B := B)]
  exact congrArg ((-1 : B) ^ _ • ·) (e.natural (NE (without S k)) (without_subset S k) _)

include e in
theorem positive (h : Positive X) : Positive Y := by
  intro j x hx
  obtain ⟨x,rfl⟩ := (e.degree (j+1)).surjective x
  rw [← comm] at hx
  obtain ⟨y,rfl⟩ := h j x ((map_eq_zero_iff _ (e.degree (j+2)).injective).mp hx)
  exact ⟨e.degree j y,(e.comm j y).symm⟩

end Faces
end IsoComm.V23.Taut
