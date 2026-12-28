import Proof.V24TautFactor
import Proof.V24TautMotion
import Proof.V24TautFace
import Proof.V24TautApply

/-!
# Removing the multiplier

Multiplication by the spectator difference product isolates a face.
If every multiple lifts, translation and the unit ideal give a lift
of the original class. The same argument removes the multiplier from
positive-degree Čech primitives.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def pull (n : ℕ) (D : Finset (Fin m)) : PolyFace n D →ₗ[R n m] (column n D).Term 1 :=
  (columns n m).pull D

theorem pull_value (p : R n m) (D : Finset (Fin m)) (S : Cell (count m n) 1) :
    pull n D (polyPack n D p) S = mk D (inc S.val (exchange n m p)) := rfl

theorem pull_closed (x : PolyFace n D) : (column n D).d 1 (pull n D x) = 0 :=
  (columns n m).closed D x

theorem isolated {j : ℕ} (x : (column n D).Term (j+1)) :
    (square n m).Isolated D (factor n D • x) := by
  intro S E h hne
  change restrictD S.val h (factor n D • x S) = 0
  obtain ⟨z,hz⟩ := mk_surj S.val D (x S)
  rw [← hz,smk,restrictD_mk,mk_zero]
  exact Ideal.mul_mem_right _ _ (factor_mem S.val h hne)

theorem remove_bottom
    (h : ∀ x, (column n D).d 1 x = 0 → ∃ p, pull n D p = factor n D • x)
    (x : (column n D).Term 1) (hx : (column n D).d 1 x = 0) :
    ∃ p, pull n D p = x := by
  change x ∈ LinearMap.range (pull n D)
  apply unweight D
  intro a
  obtain ⟨p,hp⟩ := h (motion n D 1 (-a) x) (by rw [← motion_d,hx,map_zero])
  obtain ⟨p,rfl⟩ := polyPack_surjective n D p
  refine ⟨polyPack n D (shift n D a p),?_⟩
  have e := congrArg (motion n D 1 a) hp
  rw [map_smulₛₗ,motion_cancel] at e
  refine Eq.trans ?_ e
  funext S
  exact (move_pull S.val D a p).symm

theorem remove_positive {j : ℕ}
    (h : ∀ x, (column n D).d (j+2) x = 0 →
      ∃ y, (column n D).d (j+1) y = factor n D • x)
    (x : (column n D).Term (j+2)) (hx : (column n D).d (j+2) x = 0) :
    ∃ y, (column n D).d (j+1) y = x := by
  change x ∈ LinearMap.range ((column n D).d (j+1))
  apply unweight D
  intro a
  obtain ⟨y,hy⟩ := h (motion n D (j+2) (-a) x) (by rw [← motion_d,hx,map_zero])
  refine ⟨motion n D (j+1) a y,?_⟩
  rw [← motion_d,hy,map_smulₛₗ,motion_cancel]
  rfl

end IsoComm.V23.Taut
