import Proof.V19Param
import Proof.V19McKay
import Proof.V19DepthOrdered
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Affine vector bundles in the correspondence of Definition 3.4

A bundle supplies a finite projective module on each unordered chart
and compatible restriction maps. No gluing conditions on sections
are required in the proof, so we allow arbitrary presheaves of this
form. The transform is computed using the ordered chart intersections.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring TensorProduct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
variable {n m : ℕ} {S T U : Finset (Fin (count n m))} {J : Finset (Fin n)}

def inclBase (h : S ⊆ T) : base n m S →+* base n m T :=
  Subring.inclusion fun _ hx => ⟨ordered_mono h hx.1,hx.2⟩

def inclIdeal (h : S ⊆ T) (J : Finset (Fin n)) :
    idealProduct S J →ₛₗ[inclBase h] idealProduct T J where
  toFun x := ⟨Subalgebra.inclusion (ordered_mono h) x.val,restrict_ideal h J x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Bundle (n m : ℕ) where
  obj : ∀ S : Finset (Fin (count n m)), ModuleCat.{0} (base n m S)
  [finite : ∀ S, Module.Finite (base n m S) (obj S)]
  [projective : ∀ S, Module.Projective (base n m S) (obj S)]
  res : ∀ {S T} (h : S ⊆ T), obj S →ₛₗ[inclBase h] obj T
  refl : ∀ {S} (x : obj S), res (Finset.Subset.refl _) x = x
  trans : ∀ {S T U} (h : S ⊆ T) (h' : T ⊆ U) (x : obj S),
    res h' (res h x) = res (h.trans h') x

attribute [instance] Bundle.finite Bundle.projective

local instance idealMod (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    Module (R n m) (idealProduct S J) := Submodule.module' _

scoped instance idealComm (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    SMulCommClass (base n m S) (R n m) (idealProduct S J) where
  smul_comm b r x := by
    apply Subtype.ext
    change b • (r • x.val) = r • (b • x.val)
    rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
    exact mul_left_comm _ _ _

namespace Bundle
variable (E : Bundle n m)

abbrev part (J : Finset (Fin n)) (S : Finset (Fin (count n m))) :=
  idealProduct S J ⊗[base n m S] E.obj S

instance addPart (J : Finset (Fin n)) (S : Finset (Fin (count n m))) :
    AddCommGroup (E.part J S) := 
  TensorProduct.addCommGroup (R:=↥(base n m S)) (M:=↥(idealProduct S J)) (N:=↥(E.obj S))

instance modulePart (J : Finset (Fin n)) (S : Finset (Fin (count n m))) :
    Module (R n m) (E.part J S) := 
  TensorProduct.leftModule (R:=↥(base n m S)) (M:=↥(idealProduct S J)) (N:=↥(E.obj S))

def step (J : Finset (Fin n)) (h : S ⊆ T) :
    E.part J S →ₗ[R n m] E.part J T where
  toFun x := TensorProduct.map (inclIdeal h J) (E.res h) x
  map_add' _ _ := map_add _ _ _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      simp only [smul_tmul',map_tmul,RingHom.id_apply]
      rfl

@[simp] theorem step_tmul (J : Finset (Fin n)) (h : S ⊆ T)
    (x : idealProduct S J) (y : E.obj S) :
    E.step J h (x ⊗ₜ[base n m S] y) = inclIdeal h J x ⊗ₜ[base n m T] E.res h y :=
  map_tmul .. 

def cube (J : Finset (Fin n)) : Cube (R n m) (count n m) where
  obj := E.part J
  add := E.addPart J
  module := E.modulePart J
  map h := E.step J h
  refl := by
    intro S x
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,hx,hy]
    | tmul x y => rw [step_tmul,E.refl]; rfl
  trans := by
    intro S T U h h' x
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul x y => rw [step_tmul,step_tmul,step_tmul,E.trans]; rfl

/-- The usual nonaugmented Čech complex of the pulled-back product with E. -/
def transform (J : Finset (Fin n)) : CochainComplex (ModuleCat (R n m)) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of _ ((E.cube J).Term (a+1))) (fun a =>
    ModuleCat.ofHom ((E.cube J).d (a+1))) (fun a => by
      rw [← ModuleCat.ofHom_comp,show (E.cube J).d (a+1+1) ∘ₗ (E.cube J).d (a+1) = 0
        from LinearMap.ext ((E.cube J).d_d _)]
      rfl)

end Bundle
end IsoComm.V19.Hilb

