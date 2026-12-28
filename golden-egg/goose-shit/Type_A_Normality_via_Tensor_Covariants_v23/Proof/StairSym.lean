import Proof.StairBundle
import Proof.StairPower

/-!
# Column permutations on layered expansions

Signed permutation of a product relabels only the fixed column variables
in its decoration. The step variables are intrinsic to the rows.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Equiv

variable {n m d : ℕ}

def phase (d : ℕ) (τ : Perm (Fin n)) : ℂ := ((τ.sign : ℤ) : ℂ) ^ d

def Skew (d : ℕ) (P : PolyR n m) : Prop :=
  ∀ τ : Perm (Fin n), permuteCols τ P = C (phase d τ) * P

lemma phase_square (d : ℕ) (τ : Perm (Fin n)) : phase d τ * phase d τ = 1 := by
  rw [phase,← mul_pow,← Int.cast_mul,Int.units_coe_mul_self,Int.cast_one,one_pow]

lemma Skew.twist {P : PolyR n m} (h : Skew d P) (τ : Perm (Fin n)) :
    C (phase d τ) * permuteCols τ P = P := by
  rw [h τ,← mul_assoc,← map_mul,phase_square,map_one,one_mul]

lemma Skew.add {P Q : PolyR n m} (h : Skew d P) (k : Skew d Q) : Skew d (P+Q) := by
  intro τ; rw [map_add,h τ,k τ,mul_add]

lemma Skew.sub {P Q : PolyR n m} (h : Skew d P) (k : Skew d Q) : Skew d (P-Q) := by
  intro τ; rw [map_sub,h τ,k τ,mul_sub]

lemma Skew.smul {P : PolyR n m} (h : Skew d P) (a : ℂ) : Skew d (a • P) := by
  intro τ; rw [map_smul,h τ,mul_smul_comm]

def diagonal (d : ℕ) (τ : Perm (Fin n)) : Assign n d := fun _ => τ

lemma sign_diagonal (τ : Perm (Fin n)) (σ : Assign n d) :
    sign (diagonal d τ * σ) = phase d τ * sign σ := by
  simp [sign,diagonal,phase,Finset.prod_mul_distrib]

lemma color_diagonal (e : Fin d × Fin n ≃ Fin m) (τ : Perm (Fin n)) (σ : Assign n d) :
    color e (diagonal d τ * σ) = τ ∘ color e σ := rfl

lemma height_diagonal (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (τ : Perm (Fin n)) (σ : Assign n d) :
    height e k (diagonal d τ * σ) = height e k σ ∘ τ.symm := rfl

lemma permute_mon (τ : Perm (Fin n)) (g : Fin m → Fin n) (x : Fin n → ℕ) :
    permuteCols τ (mon g x) = mon (τ ∘ g) (x ∘ τ.symm) := by
  simp only [mon,map_mul,map_prod,map_pow,permuteCols_X,gVar,xVar,permuteColsVar,
    Function.comp_apply]
  congr 1
  refine Finset.prod_equiv τ (by simp) ?_
  intro i _
  rw [Equiv.symm_apply_apply]

lemma permute_y (τ : Perm (Fin n)) (p : Y n) :
    permuteCols τ (rename yVar p) = (rename yVar (rename τ p) : PolyR n m) := by
  rw [permuteCols,rename_rename,rename_rename]
  rfl

lemma permute_pack (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (τ : Perm (Fin n)) (H : Both n m) :
    C (phase d τ) * permuteCols τ (pack e k H) = pack e k (rename (Sum.map τ id) H) := by
  rw [pack,pack,map_sum,Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft (diagonal d τ)) (by simp) ?_
  intro σ _
  rw [map_mul (permuteCols τ),permute_y]
  simp only [Equiv.coe_mulLeft,map_mul,permute_mon,
    sign_diagonal,color_diagonal,height_diagonal,rename_C,rename_rename]
  have h : (yVar (r:=m)) ∘ τ ∘ Sum.elim id (color e σ) =
      yVar ∘ Sum.elim id (τ ∘ color e σ) ∘ Sum.map τ id := by
    funext t; cases t <;> rfl
  rw [h]
  simp only [mul_assoc]

lemma skew_pack (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ)
    (Q : MvPolynomial (Fin m) ℂ) : Skew d (pack e k (rename Sum.inr Q)) := by
  intro τ
  have h := permute_pack e k τ (rename Sum.inr Q)
  rw [rename_rename] at h
  change _ = pack e k (rename Sum.inr Q) at h
  conv_rhs => rw [← h]
  rw [← mul_assoc,← map_mul,phase_square,map_one,one_mul]

open Power

def twistSum (d : ℕ) (x : Fin n → ℕ) (P : PolyR n m) : PolyR n m :=
  ∑ τ ∈ group x, C (phase d τ) * permuteCols τ P

lemma twistSum_pack (x : Fin n → ℕ) (e : Fin d × Fin n ≃ Fin m)
    (k : Fin m → ℕ) (H : Both n m) :
    twistSum d x (pack e k H) = pack e k (total x H) := by
  simp only [twistSum,permute_pack,total,pack_sum]

lemma total_invariant (x : Fin n → ℕ) (H : Both n m)
    (τ : Perm (Fin n)) (hτ : x ∘ τ = x) :
    rename (Sum.map τ id) (total x H) = total x H := by
  rw [total,map_sum]
  refine Finset.sum_equiv (Equiv.mulLeft τ) ?_ ?_
  · intro σ
    rw [mem_group,mem_group,Equiv.coe_mulLeft]
    change _ ↔ (x ∘ τ) ∘ σ = x
    rw [hτ]
  · intro σ _
    rw [rename_rename]
    congr 2
    funext t; cases t <;> rfl

end IsoComm.Chart.Stair
