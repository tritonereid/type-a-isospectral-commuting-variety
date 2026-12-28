import Proof.V19CovForm
import Mathlib.Data.Matrix.Basis

/-!
# Double centralizers over the complex numbers

A finite-dimensional proof using the blocks of an orthogonal projection.
The formulation only needs stability under left multiplication by the chosen
generators and their adjoints.
-/
noncomputable section
namespace IsoComm.V19.Centralizer
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℂ

def block (P : Mat ι →ₗ[ℂ] Mat ι) (i j : ι) : Mat ι :=
  Matrix.of fun u v => P (single v j 1) u i

lemma expand (a : Mat ι) (v j : ι) :
    a * single v j 1 = ∑ k, a k v • single k j (1 : ℂ) := by
  ext r s
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : s = j
  · subst s; simp [Matrix.mul_apply,single_apply]
  · simp [Matrix.mul_apply,Ne.symm h]

lemma left_block (P : Mat ι →ₗ[ℂ] Mat ι) (a : Mat ι) (i j u v : ι) :
    (a * block P i j) u v = (a * P (single v j 1)) u i := by
  rw [Matrix.mul_apply,Matrix.mul_apply]; rfl

lemma right_block (P : Mat ι →ₗ[ℂ] Mat ι) (a : Mat ι) (i j u v : ι) :
    (block P i j * a) u v = P (a * single v j 1) u i := by
  rw [Matrix.mul_apply,expand,map_sum,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]; rfl

lemma double {T : Mat ι} (S : Submodule ℂ (Mat ι)) (hS : (1 : Mat ι) ∈ S)
    (G : Set (Mat ι))
    (hG : ∀ a ∈ G, ∀ x ∈ S, a*x ∈ S ∧ aᴴ*x ∈ S)
    (hT : ∀ b : Mat ι, (∀ a ∈ G, a*b = b*a) → T*b = b*T) :
    T ∈ S := by
  let B := matrixPairing ι
  let P := B.residualLin S
  have hc (i j : ι) : T * block P i j = block P i j * T := by
    apply hT
    intro a ha
    have he (x : Mat ι) : P (a*x) = a * P x :=
      B.residual_nat S (LinearMap.mulLeft ℂ a) (LinearMap.mulLeft ℂ aᴴ)
        (fun z hz => (hG a ha z hz).1) (fun z hz => (hG a ha z hz).2)
        (matrix_adj a) x
    exact Matrix.ext fun u v => by rw [left_block,right_block,he]
  have ht (j : ι) : T * P (single j j 1) = P (T * single j j 1) := by
    exact Matrix.ext fun u i => by rw [← left_block,← right_block,hc]
  have ht' : T * P 1 = P (T * 1) := by
    rw [← Matrix.sum_single_one,map_sum,Finset.mul_sum,Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => ht j
  rw [show P 1 = 0 from B.residual_zero S hS,mul_zero,mul_one] at ht'
  have hd : T - P T ∈ S := B.delta S T
  rwa [← ht',sub_zero] at hd

end IsoComm.V19.Centralizer
