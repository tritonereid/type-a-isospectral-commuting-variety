import Proof.V19DepthProcesi
import Proof.V19DepthProduct

/-!
# Finite splitting and flatness of sections with the dual Procesi factor

The evaluation injection uses a single family of polynomial input tests
on all charts. The normalized trace coordinates give a chartwise linear
left inverse.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {J : Finset (Fin n)}

namespace Procesi

lemma dual_witness (hS : S.Nonempty) (t : Gen n m) :
    ∃ w : K n m, ∀ x : U S, (dual hS t x).val = orbitSum (w * x.val) := by
  unfold dual
  split
  · exact ⟨_,fun _ => rfl⟩
  · exact ⟨0,fun _ => by simp [orbitSum]⟩

def kernel (hS : S.Nonempty) (t : Gen n m) := (dual_witness hS t).choose

lemma kernel_orbit (hS : S.Nonempty) (t : Gen n m) (x : U S) :
    orbitSum (kernel hS t * x.val) = (dual hS t x).val :=
  ((dual_witness hS t).choose_spec x).symm

def tests (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    operators S J →ₗ[R n m] (Gen n m → sections S J) where
  toFun F t := ⟨_,mem_ops.mp F.property (generator n m t)⟩
  map_add' F G := funext fun t => Subtype.ext
    (map_add (moment (embed n m (generator n m t))) F.val G.val)
  map_smul' r F := funext fun t => Subtype.ext
    (map_smul (moment (embed n m (generator n m t))) r F.val)

lemma tests_val (F : operators S J) (t : Gen n m) :
    (tests S J F t).val = applyOp F.val (embed n m (generator n m t)) := rfl

def synthOp (hS : S.Nonempty) (J : Finset (Fin n)) :
    (Gen n m → sections S J) →ₗ[R n m] Op n m where
  toFun z σ := ∑ t, perm n σ (kernel hS t) * (z t).val
  map_add' z w := by
    funext σ
    simp only [Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
  map_smul' r z := by
    funext σ
    simp only [Pi.smul_apply,SetLike.val_smul,RingHom.id_apply,Finset.mul_sum,
      Algebra.smul_def,mul_left_comm (algebraMap (R n m) (K n m) r)]

lemma apply_synthOp (hS : S.Nonempty) (z : Gen n m → sections S J) (x : U S) :
    applyOp (synthOp hS J z) x.val = ∑ t, (dual hS t x).val * (z t).val := by
  change ∑ σ : Orderings m, (∑ t, perm n σ (kernel hS t) * (z t).val) * perm n σ x.val = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← kernel_orbit,orbitSum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [map_mul,mul_right_comm]

lemma synthOp_mem (hS : S.Nonempty) (z : Gen n m → sections S J) :
    synthOp hS J z ∈ operators S J := by
  apply mem_ops_iff.mpr
  intro x hx
  rw [show applyOp _ x = _ from apply_synthOp hS z (⟨x,hx⟩ : U S)]
  exact (sections S J).sum_mem fun t _ =>
    mul_section (dual hS t _).property.1 (z t).property

def retractTests (hS : S.Nonempty) (J : Finset (Fin n)) :
    (Gen n m → sections S J) →ₗ[R n m] operators S J :=
  (synthOp hS J).codRestrict _ (synthOp_mem hS)

theorem retract_tests (hS : S.Nonempty) (J : Finset (Fin n)) :
    (retractTests hS J).comp (tests S J) = LinearMap.id := by
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  apply evalLinear_inj S
  apply LinearMap.ext
  intro x
  change applyOp (synthOp hS J (tests S J F)) x.val = evalLinear S F.val x
  rw [apply_synthOp]
  have he := congrArg (evalLinear S F.val) (expand hS x)
  simp only [map_sum,map_smul] at he
  exact he

theorem tests_injective (hS : S.Nonempty) (J : Finset (Fin n)) :
    Function.Injective (tests S J) := by
  have he : Function.LeftInverse (retractTests hS J) (tests S J) :=
    fun z => DFunLike.congr_fun (retract_tests hS J) z
  exact he.injective

end Procesi

theorem flat_operators (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (J : Finset (Fin n)) : Module.Flat (B n m) (operators S J) := by
  refine Interpolation.flat_fun_retract (B n m) (sections S J) (operators S J)
    (Procesi.Gen n m) (flat_sections S hS J)
    ((Procesi.tests S J).restrictScalars (B n m))
    ((Procesi.retractTests hS J).restrictScalars (B n m)) ?_
  exact LinearMap.ext fun F => DFunLike.congr_fun (Procesi.retract_tests hS J) F

end IsoComm.V19.Hilb
