import Proof.V19CxDivision
import Proof.V19CxPiFlat
import Proof.V19DepthProcesi

/-!
# Universal ideals on unordered charts and their flat pullbacks
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Cx Coloring Matrix

def reorder (S : Finset (Fin (count n m))) (σ : Orderings m) : U S →+* U S where
  toFun x := ⟨_,perm_mem x.property σ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma reorder_inc (σ : Orderings m) (p : R n m) :
    reorder S σ (inc S p) = inc S (qPoly σ p) := Subtype.ext (perm_embed σ p)

lemma reorder_values (σ : Orderings m) (p q : ℕ) (k : Fin m) :
    reorder S σ (values S p q k) = values S p q (σ k) := by
  change reorder S σ ((inc S (px n k)) ^ p * (inc S (py n k)) ^ q) = _
  rw [map_mul,map_pow,map_pow,reorder_inc,reorder_inc,q_px,q_py]
  rfl

lemma reorder_mat (a : ↥S) (σ : Orderings m) (k j : Fin m) :
    reorder S σ (mat a k j) = mat a (σ k) j := by
  rw [mat_apply,mat_apply,reorder_values]

lemma reorder_coeff (a : ↥S) (σ : Orderings m) (p q : ℕ) (j : Fin m) :
    reorder S σ (coeff a p q j) = coeff a p q j := by
  suffices h : (fun l => reorder S σ (coeff a p q l)) = coeff a p q from congrFun h j
  apply Interpolation.injective a
  rw [eval_coeff]
  funext k
  obtain ⟨r,rfl⟩ := σ.surjective k
  have h := congrArg (reorder S σ) (sum_coeff a p q r)
  simp only [map_sum,map_mul,reorder_mat,reorder_values] at h
  exact h

lemma reorder_zpow (σ : Orderings m) (i : Fin n) (p q : ℕ) :
    reorder S σ (zpow S i p q) = zpow S i p q := by
  change reorder S σ ((inc S (zx m i)) ^ p * (inc S (zy m i)) ^ q) = _
  rw [map_mul,map_pow,map_pow,reorder_inc,reorder_inc,q_zx,q_zy]
  rfl

lemma reorder_mon (a : ↥S) (σ : Orderings m) (i : Fin n) (j : Fin m) :
    reorder S σ (mon a i j) = mon a i j :=
  reorder_zpow σ i (box a j).1.val (box a j).2.val

lemma residual_fixed (a : ↥S) (i : Fin n) (p q : ℕ) :
    fixed (Interpolation.residual a i p q).val := by
  intro σ
  suffices h : reorder S σ (Interpolation.residual a i p q) = Interpolation.residual a i p q
    from congrArg Subtype.val h
  simp only [Interpolation.residual,synth,map_sub,map_sum,map_mul,
    reorder_mon,reorder_coeff,reorder_zpow]

def baseUniversal (S : Finset (Fin (count n m))) (i : Fin n) : Ideal (base n m S) :=
  (universal S i).comap (includeBase S)

def baseProduct (S : Finset (Fin (count n m))) (J : Finset (Fin n)) : Ideal (base n m S) :=
  ∏ i ∈ J, baseUniversal S i

lemma faithful (hS : S.Nonempty) : Module.FaithfullyFlat (base n m S) (U S) := by
  have := Procesi.finite hS
  have := Procesi.flat hS
  have : FaithfulSMul (base n m S) (U S) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    exact fun x y h => Subtype.ext (congrArg (fun z : U S => z.val) h)
  infer_instance

theorem pull_universal (hS : S.Nonempty) (i : Fin n) :
    (baseUniversal S i).map (algebraMap (base n m S) (U S)) = universal S i := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
  let a := (⟨hS.choose,hS.choose_spec⟩ : ↥S)
  rw [← remainders_eq a i]
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨p,q⟩,rfl⟩
  let z : base n m S := ⟨_,(Interpolation.residual a i p q).property,
    residual_fixed a i p q⟩
  have hz : z ∈ baseUniversal S i := residual_mem a i p q
  exact Ideal.mem_map_of_mem (algebraMap (base n m S) (U S)) hz

theorem pull_product (hS : S.Nonempty) (J : Finset (Fin n)) :
    (baseProduct S J).map (algebraMap (base n m S) (U S)) = idealProduct S J := by
  let φ := Ideal.mapHom (algebraMap (base n m S) (U S))
  change φ (∏ i ∈ J, baseUniversal S i) = ∏ i ∈ J, universal S i
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => pull_universal hS i

end IsoComm.V19.Hilb.External

