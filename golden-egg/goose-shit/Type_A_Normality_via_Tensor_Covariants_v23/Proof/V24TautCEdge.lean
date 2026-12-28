import Proof.V24TautSquare
import Proof.V19CxAugment

/-!
# Pullback of a compatible family into the total complex

Only closedness of the pullbacks is used at this stage. Vanishing in
the individual columns will be deduced from the total comparison.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx V19.Cech.Direct CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] {m t : ℕ}

structure Columns (X : Square A m t) (Y : Cube A m) where
  app : ∀ S, Y.Hom (X.rows S)
  natural : ∀ {S T} (h : S ⊆ T) (D) (x : Y.obj D),
    (X.pass h).app D ((app S).app D x) = (app T).app D x

namespace Columns
variable {X : Square A m t} {Y : Cube A m} (c : Columns X Y)

def pull (D : Finset (Fin m)) : Y.obj D →ₗ[A] (X.cols D).Term 1 :=
  LinearMap.pi fun S => (c.app S.val).app D

lemma closed (D : Finset (Fin m)) (x : Y.obj D) : (X.cols D).d 1 (c.pull D x) = 0 := by
  let y : (X.cols D).Term 0 := fun S => (c.app S.val).app D x
  have h : c.pull D x = (X.cols D).d 0 y := by
    funext S
    obtain ⟨i,rfl⟩ := vertex_onto S
    rw [d_vertex]
    exact (c.natural (Finset.empty_subset {i}) D x).symm
  rw [h,Cube.d_d]

def lift (i : ℕ) : Y.Term i →ₗ[A] X.block i 0 :=
  LinearMap.pi fun S => (c.app S.val).degree i

lemma lift_col (i : ℕ) (x : Y.Term i) (D : Cell m i) :
    (fun S => c.lift i x S D) = c.pull D.val (x D) := rfl

lemma lift_closed (i : ℕ) (x : Y.Term i) : X.grid.v i 0 (c.lift i x) = 0 := by
  change ((-1 : A) ^ i • X.w i 0) (c.lift i x) = 0
  rw [LinearMap.smul_apply]
  have h : X.w i 0 (c.lift i x) = 0 := by
    funext S D
    rw [Square.w_col,c.lift_col,c.closed]
    rfl
  rw [h,smul_zero]

lemma comm (i : ℕ) (x : Y.Term i) :
    X.grid.h i 0 (c.lift i x) = c.lift (i+1) (Y.d i x) :=
  funext fun S => (c.app S.val).comm i x

def component (i : ℕ) : Y.Term i →ₗ[A] X.grid.slice i :=
  ((X.grid.atom i 0).comp (c.lift i)).codRestrict _ fun x => X.grid.atom_mem (i := i) (j := 0) (c.lift i x)

lemma component_comm (i : ℕ) (x : Y.Term i) :
    X.grid.diff i (c.component i x) = c.component (i+1) (Y.d i x) := by
  apply Subtype.ext
  exact (X.grid.atom_closed (i := i) (c.lift i x) (c.lift_closed i x)).trans
    (congrArg (X.grid.atom (i+1) 0) (c.comm i x))

def inclusion : Y.complex ⟶ X.grid.total where
  f i := ModuleCat.ofHom (c.component i)
  comm' := by
    intro i j h
    change i + 1 = j at h
    subst j
    rw [X.grid.total_d]
    dsimp only [Cube.complex,CochainComplex.of]
    rw [CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (c.component_comm i))

end Columns
end IsoComm.V23.Taut
