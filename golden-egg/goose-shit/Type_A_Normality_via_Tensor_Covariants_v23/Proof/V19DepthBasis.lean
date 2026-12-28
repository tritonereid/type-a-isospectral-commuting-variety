import Proof.V19Param
import Proof.V19DepthDen
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Interpolation on an ordered Hilbert chart

The chosen Plücker coordinate gives a square matrix of values at the
ordered points. Its columns are linearly independent over the chart
ring and every unbounded monomial column is in their span. Cramer's
rule divides by the chosen determinant only after the numerator has
been shown to lie in the alternant ideal.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Matrix
variable {n m : ℕ} {S : Finset (Fin (count n m))}

namespace Interpolation
variable (a : ↥S)

abbrev box := (index n m a.val).val

def mat : Matrix (Fin m) (Fin m) (U S) :=
  (inc S).mapMatrix (evalMatrix n (box a))

def values (S : Finset (Fin (count n m))) (p q : ℕ) (k : Fin m) : U S :=
  xp S k ^ p * yp S k ^ q

def mon (i : Fin n) (j : Fin m) : U S :=
  Xe S i ^ (box a j).1.val * Ye S i ^ (box a j).2.val

lemma mat_apply (k j : Fin m) :
    mat a k j = values S (box a j).1.val (box a j).2.val k := by
  change inc S (px n k ^ (box a j).1.val * py n k ^ (box a j).2.val) = _
  rw [map_mul,map_pow,map_pow]
  rfl

lemma det_mat : (mat a).det = inc S (delta n (box a)) :=
  ((inc S).map_det (evalMatrix _ _)).symm

lemma det_ne : (mat a).det ≠ 0 := by
  rw [det_mat]
  exact mt (map_eq_zero_iff _ (inc_inj S)).mp (index n m a.val).property

theorem injective : Function.Injective (mat a).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (det_ne a)

lemma mat_base (k j : Fin m) : BaseOnly (mat a k j) := by
  rw [mat_apply,values]
  intro φ
  rw [map_mul,map_pow,map_pow,base_xp S k φ,base_yp S k φ]

lemma eval_mon (i : Fin n) (j k : Fin m) : evalZ S i k (mon a i j) = mat a k j := by
  rw [mat_apply,values,mon,map_mul,map_pow,map_pow,evalZ,setZ_Xe,setZ_Ye]
  rfl

lemma update_mem (p q : ℕ) (j : Fin m) :
    ((evalMatrix n (box a)).updateCol j (fun k => px n k ^ p * py n k ^ q)).det ∈
      altIdeal n m := by
  let u := fun l => if l = j then p else (box a l).1.val
  let v := fun l => if l = j then q else (box a l).2.val
  have he : ((evalMatrix n (box a)).updateCol j (fun k => px n k ^ p * py n k ^ q)).det =
      Alternant.det (px n) (py n) u v := by
    rw [← Matrix.det_transpose,Alternant.det]
    congr 1
    ext l k : 1
    by_cases h : l = j <;> simp [u,v,evalMatrix,h]
  rw [he]
  have hJ : altIdeal n m = Alternant.alt (px n) (py n) := by
    unfold altIdeal Alternant.alt
    congr 2
    exact funext (delta_minor n)
  rw [hJ]
  exact Alternant.det_mem _ _ _ _

lemma det_dvd (p q : ℕ) (j : Fin m) :
    (mat a).det ∣ (mat a).cramer (values S p q) j := by
  let M := (evalMatrix n (box a)).updateCol j (fun k => px n k ^ p * py n k ^ q)
  let D := delta n (box a)
  have hD : embed n m D ≠ 0 := mt embed_zero.mp (index n m a.val).property
  have h : embed n m M.det / embed n m D ∈ ordered n m S :=
    div_mem_one a.property (update_mem a p q j)
  have he : (mat a).cramer (values S p q) j = inc S M.det := by
    rw [Matrix.cramer_apply,RingHom.map_det]
    congr 1
    ext k l : 1
    change (mat a).updateCol j _ k l = inc S (M k l)
    unfold M
    rw [Matrix.updateCol_apply,Matrix.updateCol_apply]
    by_cases hl : l = j
    · rw [ite_eq_left hl,ite_eq_left hl,map_mul,map_pow,map_pow]
      rfl
    · rw [ite_eq_right hl,ite_eq_right hl]
      rfl
  rw [he,det_mat]
  refine ⟨⟨_,h⟩,?_⟩
  exact Subtype.ext (mul_div_cancel₀ _ hD).symm

set_option synthInstance.maxHeartbeats 100000 in
theorem exists_coeff (p q : ℕ) : ∃ v, mat a *ᵥ v = values S p q := by
  choose v hv using fun j => det_dvd a p q j
  have h : (mat a).cramer (values S p q) = (mat a).det • v := funext hv
  have he := (mat a).mulVec_cramer (values S p q)
  rw [h,Matrix.mulVec_smul] at he
  exact ⟨v,funext fun k => mul_left_cancel₀ (det_ne a) (congrFun he k)⟩

def coeff (p q : ℕ) := (exists_coeff a p q).choose

lemma eval_coeff (p q : ℕ) : mat a *ᵥ coeff a p q = values S p q :=
  (exists_coeff a p q).choose_spec

lemma sum_coeff (p q : ℕ) (k : Fin m) :
    ∑ j, mat a k j * coeff a p q j = values S p q k :=
  congrFun (eval_coeff a p q) k

set_option synthInstance.maxHeartbeats 100000 in
lemma coeff_base (p q : ℕ) (j : Fin m) : BaseOnly (coeff a p q j) := by
  intro φ
  suffices h : (fun l => φ.act S (coeff a p q l)) = coeff a p q from congrFun h j
  apply injective a
  rw [eval_coeff]
  funext k
  have h := congrArg (φ.act S) (sum_coeff a p q k)
  simp only [map_sum,map_mul,mat_base a _ _ φ,values,map_pow,base_xp S k φ,base_yp S k φ] at h
  exact h

theorem chart_basis (p q : ℕ) :
    ∃! v : Fin m → U S, ∀ k, ∑ j, mat a k j * v j = values S p q k :=
  ⟨coeff a p q,sum_coeff a p q,fun _ hv => injective a ((funext hv).trans (eval_coeff a p q).symm)⟩

end Interpolation
end IsoComm.V19.Hilb
