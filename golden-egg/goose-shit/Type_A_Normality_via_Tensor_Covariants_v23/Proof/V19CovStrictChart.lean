import Proof.V19DepthBasis
import Proof.V19DepthCurveSlope
import Proof.V19CovStrictMap

/-!
# Multiplication matrices in the tautological interpolation basis
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Matrix Interpolation
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))} (a : ↥S)

/-- The primary Vandermonde divided by the distinguished chart minor. -/
def tiltedRatio (c : ℂ) : U S :=
  ⟨embed n m (Curve.slopeDet n m c) / embed n m (delta n (box a)),
    div_mem_one a.property (Curve.slope_mem n m c)⟩

lemma tiltedRatio_zero :
    tiltedRatio a 0 =
      (⟨ratio (powers m) (index n m a.val),ratio_mem _ a.property⟩ : U S) := by
  have he : Curve.slopeDet n m 0 = delta n (powers m) := by
    rw [← Curve.shear_delta,Curve.shear_apply]
    have h : Curve.tilt n m 0 = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      rintro ((i|i)|(j|j)) <;> simp [Curve.tilt,Curve.primary,px,py,zx,zy]
    rw [h];rfl
  apply Subtype.ext
  change embed n m (Curve.slopeDet n m 0) / _ = _
  rw [he]
  rfl

namespace Strict

def ratioAt (b : Box m) : U S := ⟨ratio b (index n m a.val),ratio_mem b a.property⟩

lemma det_ratioAt (b : Box m) :
    (mat a).det * ratioAt a b = inc S (delta n b) := by
  rw [det_mat]
  apply Subtype.ext
  exact mul_div_cancel₀ _ (mt embed_zero.mp (index n m a.val).property)

lemma det_tilted (c : ℂ) :
    (mat a).det * tiltedRatio a c = inc S (Curve.slopeDet n m c) := by
  rw [det_mat]
  apply Subtype.ext
  exact mul_div_cancel₀ _ (mt embed_zero.mp (index n m a.val).property)

def monMat (p q : ℕ) : Matrix (Fin m) (Fin m) (U S) :=
  of fun i j => coeff a (p + (box a j).1.val) (q + (box a j).2.val) i

lemma mat_mul_monMat (p q : ℕ) (k j : Fin m) :
    (mat a * monMat a p q) k j = values S p q k * mat a k j := by
  rw [Matrix.mul_apply]
  change (∑ i, mat a k i * coeff a (p + (box a j).1.val) (q + (box a j).2.val) i) = _
  rw [sum_coeff,mat_apply,values,values,values,pow_add,pow_add]
  ring

lemma eval_mul (p q : ℕ) (z : Fin m → U S) (k : Fin m) :
    (mat a *ᵥ (monMat a p q *ᵥ z)) k =
      values S p q k * (mat a *ᵥ z) k := by
  rw [mulVec_mulVec]
  simp only [mulVec,dotProduct,mat_mul_monMat,mul_assoc,Finset.mul_sum]

lemma values_mul (p q r t : ℕ) :
    monMat a p q *ᵥ coeff a r t = coeff a (p+r) (q+t) := by
  apply Interpolation.injective a
  funext k
  rw [eval_mul,eval_coeff,eval_coeff,values,values,values,pow_add,pow_add]
  ring

lemma coeff_box (j : Fin m) :
    coeff a (box a j).1.val (box a j).2.val = Pi.single j 1 := by
  apply Interpolation.injective a
  rw [eval_coeff,mulVec_single_one]
  exact funext (fun k => (mat_apply a k j).symm)

def tiltedMat (c : ℂ) : Matrix (Fin m) (Fin m) (U S) :=
  monMat a 1 0 + inc S (MvPolynomial.C c) • monMat a 0 1

lemma eval_tilted (c : ℂ) (z : Fin m → U S) (k : Fin m) :
    (mat a *ᵥ (tiltedMat a c *ᵥ z)) k =
      inc S (Curve.primary n c k) * (mat a *ᵥ z) k := by
  rw [tiltedMat,add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    eval_mul,eval_mul,values,values,Curve.primary,map_add,map_mul]
  change (xp S k ^ 1 * yp S k ^ 0) * _ + _ • ((xp S k ^ 0 * yp S k ^ 1) * _) =
    (xp S k + _ * yp S k) * _
  rw [smul_eq_mul];ring

lemma eval_y (z : Fin m → U S) (k : Fin m) :
    (mat a *ᵥ (monMat a 0 1 *ᵥ z)) k = inc S (py n k) * (mat a *ᵥ z) k := by
  rw [eval_mul,values,pow_zero,pow_one,one_mul]
  rfl

end Strict
end IsoComm.V19.Hilb
