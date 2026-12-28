import Proof.StairSym

/-!
# Coefficients on a fixed initial level

The projection at a path extracts a full polynomial in the second
coordinates. Its behaviour under column permutations controls the action
of the stabilizer of the initial levels.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Equiv

variable {n m d : ℕ}

def slice (z : Idx n m) (P : PolyR n m) : Y n := yCoeff (exps z) P

lemma slice_poly (S : Finset (Idx n m)) (F : Idx n m → Y n) (z : Idx n m) :
    slice z (poly S F) = if z ∈ S then F z else 0 := yCoeff_poly _ _ _

lemma slice_term (z w : Idx n m) (p : Y n) :
    slice z (rename yVar p * mon w.2 w.1) = if z = w then p else 0 := by
  simpa [poly] using slice_poly {w} (fun _ => p) z

lemma slice_sum {ι : Type*} (z : Idx n m) (S : Finset ι) (P : ι → PolyR n m) :
    slice z (∑ i ∈ S, P i) = ∑ i ∈ S, slice z (P i) := by
  unfold slice yCoeff Project.block
  rw [map_sum,coeff_sum]

lemma slice_zero (z : Idx n m) : slice z 0 = 0 := by
  simp [slice,yCoeff,Project.block]

lemma slice_add (z : Idx n m) (P Q : PolyR n m) :
    slice z (P+Q) = slice z P + slice z Q := by
  unfold slice yCoeff Project.block
  rw [map_add]; rfl

lemma slice_sub (z : Idx n m) (P Q : PolyR n m) :
    slice z (P-Q) = slice z P - slice z Q := by
  unfold slice yCoeff Project.block
  rw [map_sub]; rfl

lemma slice_smul (z : Idx n m) (a : ℂ) (P : PolyR n m) :
    slice z (a • P) = a • slice z P := by
  unfold slice yCoeff Project.block
  rw [map_smul]; rfl

lemma slice_const (z : Idx n m) (a : ℂ) (P : PolyR n m) :
    slice z (C a * P) = C a * slice z P := by
  simpa only [Algebra.smul_def,algebraMap_eq] using slice_smul z a P

def moveIdx (τ : Perm (Fin n)) (z : Idx n m) : Idx n m :=
  (z.1 ∘ τ.symm, τ ∘ z.2)

lemma moveIdx_inv (τ : Perm (Fin n)) (z : Idx n m) :
    moveIdx τ.symm (moveIdx τ z) = z := by
  apply Prod.ext <;> funext i <;> simp [moveIdx]

lemma moveIdx_inj (τ : Perm (Fin n)) : Function.Injective (moveIdx (m:=m) τ) :=
  Function.LeftInverse.injective (moveIdx_inv τ)

lemma slice_permute (τ : Perm (Fin n)) (S : Finset (Idx n m)) (F : Idx n m → Y n)
    (z : Idx n m) : slice (moveIdx τ z) (permuteCols τ (poly S F)) =
    rename τ (slice z (poly S F)) := by
  rw [poly,map_sum,slice_sum,slice_sum,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul,permute_y,permute_mon]
  change slice _ (rename yVar _ * mon (moveIdx τ w).2 (moveIdx τ w).1) = _
  simp only [slice_term,(moveIdx_inj τ).eq_iff,apply_ite (rename τ),map_zero]

lemma slice_twistSum (d : ℕ) (x : Fin n → ℕ) (S : Finset (Idx n m))
    (F : Idx n m → Y n) (hx : ∀ z ∈ S, z.1 ≠ x) (g : Fin m → Fin n) :
    slice (x,g) (twistSum d x (poly S F)) = 0 := by
  rw [twistSum,slice_sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  let z : Idx n m := moveIdx τ.symm (x,g)
  have hz : z.1 = x := Power.mem_group.mp hτ
  have hn : z ∉ S := fun h => hx z h hz
  have he : moveIdx τ z = (x,g) := moveIdx_inv τ.symm _
  rw [slice_const,← he,slice_permute,slice_poly,ite_eq_right_iff.mpr (fun h => (hn h).elim),
    map_zero,mul_zero]

lemma slice_pack_ext (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (x : Fin n → ℕ) (H K : Both n m)
    (h : ∀ σ : Assign n d, height e k σ = x →
      rename (Sum.elim id (color e σ)) H = rename (Sum.elim id (color e σ)) K)
    (g : Fin m → Fin n) :
    slice (x,g) (pack e k H) = slice (x,g) (pack e k K) := by
  rw [pack,pack,slice_sum,slice_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let z := (height e k σ, color e σ)
  change slice _ (rename yVar _ * mon z.2 z.1) = slice _ (rename yVar _ * mon z.2 z.1)
  rw [slice_term,slice_term]
  split
  · next he => rw [h σ (congrArg Prod.fst he.symm)]
  · rfl

end IsoComm.Chart.Stair
