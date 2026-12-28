import Proof.V24TautTransport

/-!
# The marked column and the kernel of the sheaf Čech differential
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 145000

variable {A : Type} [CommRing A] {t : ℕ} {X Y : Cube A t}

def Faces.ker (e : Faces X Y)
    (h : ∀ S hS (r : A) x, e.app S hS (r • x) = r • e.app S hS x) :
    LinearMap.ker (X.d 1) ≃ₗ[A] LinearMap.ker (Y.d 1) where
  toFun x := ⟨e.degree 0 x.val, by
    rw [LinearMap.mem_ker,← e.comm 0,LinearMap.mem_ker.mp x.property,map_zero]⟩
  invFun y := ⟨(e.degree 0).symm y.val,by
    rw [LinearMap.mem_ker]
    apply (e.degree 1).injective
    rw [e.comm 0,AddEquiv.apply_symm_apply,LinearMap.mem_ker.mp y.property,map_zero]⟩
  left_inv _ := Subtype.ext ((e.degree 0).symm_apply_apply _)
  right_inv _ := Subtype.ext ((e.degree 0).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add (e.degree 0) _ _)
  map_smul' r x := Subtype.ext (funext fun S => h S.val (Faces.NE S) r (x.val S))

open V19 V19.Hilb V19.Hilb.Glued

def fromCharts (n : ℕ) {m : ℕ} (D : Finset (Fin m)) :
    Faces (column n D) (openCube n D) where
  app _ hS := (chartFace hS D).toAddEquiv
  natural hS h x := chartFace_step hS h x

def openKernel (n : ℕ) {m : ℕ} (D : Finset (Fin m)) :
    PolyFace n D ≃ₗ[R n m] LinearMap.ker ((openCube n D).d 1) :=
  (kernelEquiv n D).trans ((fromCharts n D).ker fun _ hS r x =>
    map_smul (chartFace hS D) r x)

end IsoComm.V23.Taut
