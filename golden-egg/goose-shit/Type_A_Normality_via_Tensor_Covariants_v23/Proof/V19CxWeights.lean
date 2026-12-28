import Proof.V19CxForms
import Proof.V19CxDeflate

/-!
# Finite-rank affine weights obtained from the homogeneous equations
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

open Compress

def scalar (n m : ℕ) (z : ℂ) : K n m := embed n m (algebraMap ℂ (R n m) z)

lemma form_val (N : ℕ) (i : Fin (count n m)) (c : Fin (count n m) → ℂ) :
    (form N i c).val = ∑ j, scalar n m (c j) * rat i j ^ N := by
  change (ordered n m {i}).val (form N i c) = _
  rw [form,combination,map_sum]
  exact Finset.sum_congr rfl fun j _ => rfl

lemma weights_aux {L : Type} [Field L] {z : L} (hz : z ≠ 0) (a b c e : L) (N : ℕ) :
    z * (a / z / b ^ N * (c * e ^ N)) = a * c * (e / b) ^ N := by
  rw [← mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ hz,div_pow,
    div_mul_eq_mul_div,← mul_assoc,← mul_div_assoc]

theorem small (P : Ideal (R n m)) [P.IsPrime] {d : ℕ}
    (hd : ∀ i : Fin (count n m), ringKrullDim (P.Fiber (chart i)) ≤ d) : Small P (d+1) := by
  intro N
  obtain ⟨c,b,a,hb,ha⟩ := coefficients P N hd
  have hb' (i) : embed n m (b i) ≠ 0 := fun h => hb i (show b i ∈ P from (embed_zero.mp h).symm ▸ P.zero_mem)
  let u := fun (i : Fin (count n m)) (k : Fin (d+1)) => (a i k).val / embed n m (b i) / minor n m i ^ N
  let v := fun k j => scalar n m (c k j) * minor n m j ^ N
  let W : Weights (count n m) (K n m) := fun i => ∑ k, u i k • v k
  let w := fun i j => ∑ k, (a i k).val * scalar n m (c k j)
  have he (i j) : embed n m (b i) * W i j = w i j * rat i j ^ N := by
    simp only [W,w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => weights_aux (hb' i) _ _ _ _ _
  refine ⟨W,fun i => ?_,⟨u,v,fun _ => rfl⟩,fun i j => ⟨b i,hb i,w i j,?_,he i j⟩⟩
  · apply mul_left_cancel₀ (hb' i)
    rw [Finset.mul_sum,mul_one]
    simp only [he,w,Finset.sum_mul]
    rw [Finset.sum_comm]
    have h := congrArg (ordered n m {i}).val (ha i)
    rw [map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [map_mul]
    change _ = (a i k).val * (form N i (c k)).val
    rw [form_val,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · exact sum_mem fun k _ => mul_mem (a i k).property (poly_mem _ _)

end IsoComm.V19.Hilb.Shrink
