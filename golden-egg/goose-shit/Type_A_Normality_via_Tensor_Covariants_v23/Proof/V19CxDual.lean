import Proof.V19CxTensorRes

/-!
# Restriction of the dual ordered algebra by a local dual basis
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Procesi

abbrev Dual (S : Finset (Fin (count n m))) := Module.Dual (base n m S) (U S)

def dualResAt (a : ↥S) (h : S ⊆ T) (f : Dual S) : Dual T :=
  ∑ j, inclBase h (f (onChart S ((localSep a).left j))) •
    normalizedTrace (⟨a.val,h a.property⟩ : ↥T) ((localSep a).right j)

theorem dualResAt_apply (a : ↥S) (h : S ⊆ T) (f : Dual S) (x : U S) :
    dualResAt a h f (orderedRes h x) = inclBase h (f x) := by
  have he := congrArg (fun z => inclBase h (f z)) (local_expand a x)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul] at he
  rw [← he,dualResAt,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
  rfl

def dualRes (hS : S.Nonempty) (h : S ⊆ T) : Dual S →ₛₗ[inclBase h] Dual T where
  toFun := dualResAt (⟨hS.choose,hS.choose_spec⟩ : ↥S) h
  map_add' _ _ := by
    simp only [dualResAt,LinearMap.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [dualResAt,LinearMap.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]

lemma dualRes_apply (hS : S.Nonempty) (h : S ⊆ T) (f : Dual S) (x : U S) :
    dualRes hS h f (orderedRes h x) = inclBase h (f x) :=
  dualResAt_apply _ _ _ _

lemma dual_ext (hS : S.Nonempty) {f g : Dual S}
    (h : ∀ p, f (onChart S p) = g (onChart S p)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← expand hS x]
  simp only [map_sum,map_smul,h]

lemma dualRes_trans {V : Finset (Fin (count n m))} (hS : S.Nonempty) (h : S ⊆ T)
    (h' : T ⊆ V) (f : Dual S) :
    dualRes (hS.mono h) h' (dualRes hS h f) = dualRes hS (h.trans h') f := by
  apply dual_ext ((hS.mono h).mono h')
  intro p
  change dualRes (hS.mono h) h' (dualRes hS h f) (orderedRes h' (orderedRes h (onChart S p))) =
    dualRes hS (h.trans h') f (orderedRes (h.trans h') (onChart S p))
  rw [dualRes_apply,dualRes_apply,dualRes_apply]
  rfl

end IsoComm.V19.Hilb.External

