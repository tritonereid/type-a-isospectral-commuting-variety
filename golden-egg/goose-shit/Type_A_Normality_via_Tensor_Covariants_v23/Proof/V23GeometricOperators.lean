import Proof.V19CxOpGlobal
import Proof.V19CxTensorAction
import Proof.V19CxFrameProcesi
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Regular skew operators and affine endomorphisms of the dual Procesi bundle -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open Cx Coloring External Smooth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma transpose_bijective {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [Module.IsReflexive A V] :
    Function.Bijective (fun f : Module.End A V => f.dualMap) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv A V).injective
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (DFunLike.congr_fun h z) x
  · intro g
    let e := Module.evalEquiv A V
    refine ⟨e.symm.toLinearMap.comp (g.dualMap.comp e.toLinearMap),?_⟩
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro x
    exact Module.apply_evalEquiv_symm_apply A V z (g.dualMap (e x))

def value (F : operators S ∅) : Module.End (A S) (U S) where
  toFun x := ⟨applyOp F.val x.val,by
    have h := mem_ops_iff.mp F.property x.val x.property
    rw [sections_empty] at h
    exact h⟩
  map_add' _ _ := Subtype.ext (applyOp_add _ _ _)
  map_smul' r _ := Subtype.ext (applyOp_fixed _ r.property.2 _)

lemma value_bijective (S : Finset (Fin (count n m))) : Function.Bijective (value (S:=S)) := by
  constructor
  · intro F G h
    apply Subtype.ext
    apply evalLinear_inj S
    exact LinearMap.ext fun x => congrArg Subtype.val (DFunLike.congr_fun h x)
  · intro g
    let f : HomToField S := {
      toFun x := (g x).val
      map_add' x y := congrArg Subtype.val (map_add g x y)
      map_smul' r x := congrArg Subtype.val (map_smul g r x) }
    obtain ⟨F,hF⟩ := evalLinear_surj S f
    refine ⟨⟨F,(valued_iff F).mp ?_⟩,?_⟩
    · rw [hF]
      intro x
      rw [sections_empty]
      exact (g x).property
    · exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hF x)

def dualValue : operators S ∅ →+ Module.End (A S) (Dual S) where
  toFun F := (value F).dualMap
  map_zero' := by
    ext f x : 2
    change f (value 0 x) = 0
    have h : value 0 x = 0 := Subtype.ext (map_zero (moment x.val))
    rw [h,map_zero]
  map_add' F G := by
    ext f x : 2
    change f (value (F+G) x) = f (value F x) + f (value G x)
    have h : value (F+G) x = value F x + value G x :=
      Subtype.ext (map_add (moment x.val) F.val G.val)
    rw [h,map_add]

def dualEnd (hS : S.Nonempty) : operators S ∅ ≃+ Module.End (A S) (Dual S) := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact AddEquiv.ofBijective dualValue
    (transpose_bijective.comp (value_bijective S))

lemma dualEnd_apply (hS : S.Nonempty) (F : operators S ∅) (f : Dual S) (x : U S) :
    dualEnd hS F f x = f (value F x) := rfl

lemma dualEnd_step (hS : S.Nonempty) (h : S ⊆ T) (F : operators S ∅) (f : Dual S) :
    dualEnd (hS.mono h) ⟨F.val,operators_mono h F.property⟩ (dualRes hS h f) =
      dualRes hS h (dualEnd hS F f) := by
  apply dual_ext (hS.mono h)
  intro p
  let y := onChart S p
  change dualRes hS h f (orderedRes h (value F y)) =
    dualRes hS h (dualEnd hS F f) (orderedRes h y)
  rw [dualRes_apply,dualRes_apply,dualEnd_apply]

end IsoComm.V19.Hilb.Geometric
