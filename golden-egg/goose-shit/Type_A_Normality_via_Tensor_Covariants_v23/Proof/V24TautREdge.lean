import Proof.V24TautSquare
import Proof.V24TautOrdinary
import Proof.V19CxFlabbyCube
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Horizontal augmentation of the marked Čech square

The comparison works over an arbitrary coordinate change e. The inverse
change on each chart is semilinear, and all signs are preserved.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx V19.Cech.Direct CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : Type} [CommRing A] [CommRing B] {m t : ℕ}

lemma inhabited_cell {j : ℕ} (S : Cell t (j+1)) : S.val.Nonempty :=
  Finset.card_pos.mp (by rw [S.property]; omega)

structure Rows (X : Square A m t) (Y : Cube B t) (e : A ≃+* B) where
  app : ∀ S, Y.obj S →ₛₗ[e.symm.toRingHom] (X.rows S).Term 0
  natural : ∀ {S T} (h : S ⊆ T) (x : Y.obj S),
    (X.pass h).degree 0 (app S x) = app T (Y.map h x)
  inj : ∀ {S}, S.Nonempty → Function.Injective (app S)
  ker : ∀ {S}, S.Nonempty → Function.Exact (app S) ((X.rows S).d 0)
  ex : ∀ {S}, S.Nonempty → V19.Cech.Direct.Exact (X.rows S)

namespace Rows
variable {X : Square A m t} {Y : Cube B t} {e : A ≃+* B} (r : Rows X Y e)

abbrev src (Y : Cube B t) (e : A ≃+* B) :=
  ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (ordinary Y)

def lift (j : ℕ) : (src Y e).X j →ₗ[A] X.block 0 j where
  toFun x S := r.app S.val (x S)
  map_add' x y := funext fun S => map_add _ (x S) (y S)
  map_smul' a x := by
    funext S
    change r.app S.val (e a • x S) = a • r.app S.val (x S)
    rw [map_smulₛₗ,show e.symm.toRingHom (e a) = a from e.symm_apply_apply a]

lemma comm (j : ℕ) (x : (src Y e).X j) :
    X.grid.v 0 j (r.lift j x) = r.lift (j+1) ((src Y e).d j (j+1) x) := by
  change ((-1 : A) ^ 0 • X.w 0 j) (r.lift j x) =
    r.lift (j+1) (((ModuleCat.restrictScalars e.toRingHom).map
      ((ordinary Y).d j (j+1))) x)
  rw [pow_zero,one_smul,ordinary_d]
  funext S
  rw [Square.w_row]
  change _ = r.app S.val (Y.d (j+1) x S)
  rw [Cube.d_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ,sign,sign,map_pow,map_neg,map_one]
  exact congrArg (sign A S.val k.val • ·) (r.natural (without_subset S k) (x (without S k)))

def edge : Bicomplex.Edge X.grid.flip (src Y e) where
  app := r.lift
  comm := r.comm
  inj j := fun _ _ h => funext fun S => r.inj (inhabited_cell S) (congrFun h S)
  ker j := by
    intro y
    change X.h 0 j y = 0 ↔ ∃ x, r.lift j x = y
    constructor
    · intro hy
      have hh (S : Cell t (j+1)) := (r.ker (inhabited_cell S) _).mp (congrFun hy S)
      choose x hx using hh
      exact ⟨x,funext hx⟩
    · rintro ⟨x,rfl⟩
      exact funext fun S => (r.ker (inhabited_cell S) _).mpr ⟨x S,rfl⟩
  ex j i := by
    intro y
    change X.h (i+1) j y = 0 ↔ ∃ x, X.h i j x = y
    constructor
    · intro hy
      have hh (S : Cell t (j+1)) := r.ex (inhabited_cell S) i _ (congrFun hy S)
      choose x hx using hh
      exact ⟨x,funext hx⟩
    · rintro ⟨x,rfl⟩
      exact X.grid.hh i j x

def inclusion : src Y e ⟶ X.grid.total := r.edge.incl ≫ X.grid.transpose.hom

instance quasiIso : QuasiIso r.inclusion := by
  unfold inclusion
  infer_instance

end Rows
end IsoComm.V23.Taut
