import Proof.V19CxFrameOrdered
import Proof.V19CxFrameDualBase
import Proof.V19CxFrameTransport

/-!
# The marked Procesi bundle and its dual are the corresponding pullbacks
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct External
variable {W : Finset (Fin (count n m))}
attribute [local instance] insertAlg markAlg mark_tower

abbrev DualPull (S : Finset (Fin (count n m))) :=
  A S ⊗[A (bare S)] Dual (bare S)

def dualEquiv (a : ↥S) : DualPull S ≃ₗ[A S] Dual S := by
  have hb : (bare S).Nonempty := ⟨_,(erasePoints a).property⟩
  have := Procesi.finite hb
  have := Procesi.projective hb
  exact dualChange (orderedEquiv a).toLinearEquiv

theorem dualEquiv_tmul (a : ↥S) (x : A S) (f : Dual (bare S)) (u : U (bare S)) :
    dualEquiv a (x ⊗ₜ[A (bare S)] f) (insertU S u) = x * insertA S (f u) := by
  have hb : (bare S).Nonempty := ⟨_,(erasePoints a).property⟩
  have := Procesi.finite hb
  have := Procesi.projective hb
  have h := dualChange_apply (orderedEquiv a).toLinearEquiv x f u
  change dualEquiv a _ (orderedEquiv a _) = _ at h
  rw [orderedEquiv_tmul,one_smul] at h
  exact h

theorem dual_marked_ext (a : ↥S) {f g : Dual S}
    (h : ∀ u : U (bare S), f (insertU S u) = g (insertU S u)) : f = g := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (orderedEquiv a).surjective v
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [orderedEquiv_tmul,map_smul,map_smul,h]

def markRes (h : S ⊆ W) : A S →ₛₗ[inclBase (bare_mono h)] A W where
  toFun := inclBase h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def procesiRes (h : S ⊆ W) : ProcesiPull S →ₛₗ[inclBase (bare_mono h)] ProcesiPull W :=
  TensorProduct.map (markRes h) (orderedRes (bare_mono h))

theorem ordered_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (x : ProcesiPull S) :
    orderedEquiv b (procesiRes h x) = orderedRes h (orderedEquiv a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul y z =>
    rw [procesiRes,map_tmul,orderedEquiv_tmul,orderedEquiv_tmul,map_smulₛₗ]
    rfl


theorem insertU_smul (x : A (bare S)) (y : U (bare S)) :
    insertU S (x • y) = insertA S x • insertU S y :=
  Subtype.ext (map_mul (insertK n m) _ _)

theorem dual_marked_poly (a : ↥S) {f g : Dual S}
    (h : ∀ p : R 0 m, f (insertU S (onChart (bare S) p)) =
      g (insertU S (onChart (bare S) p))) : f = g := by
  apply dual_marked_ext a
  intro u
  rw [← Procesi.expand (S:=bare S) ⟨_,(erasePoints a).property⟩ u]
  simp only [map_sum,insertU_smul,map_smul,h]

def dualPullRes (a : ↥S) (h : S ⊆ W) :
    DualPull S →ₛₗ[inclBase (bare_mono h)] DualPull W :=
  TensorProduct.map (markRes h) (dualRes ⟨_,(erasePoints a).property⟩ (bare_mono h))

theorem dual_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (x : DualPull S) :
    dualEquiv b (dualPullRes a h x) = dualRes ⟨_,a.property⟩ h (dualEquiv a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul y z =>
    rw [dualPullRes,map_tmul]
    apply dual_marked_poly b
    intro p
    let v := onChart (bare S) p
    change dualEquiv b _ (insertU W (orderedRes (bare_mono h) v)) =
      dualRes _ h _ (orderedRes h (insertU S v))
    erw [dualEquiv_tmul,dualRes_apply,dualRes_apply,dualEquiv_tmul,map_mul]
    rfl

end IsoComm.V19.Hilb.Frame

