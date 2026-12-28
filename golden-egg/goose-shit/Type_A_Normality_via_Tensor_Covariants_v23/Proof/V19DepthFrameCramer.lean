import Proof.V19DepthFrameDiagonal

/-! # Cramer's formula with the same polynomial word labels on both charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Words
variable {n m : ℕ} {S : Finset (Fin (count n m))}

set_option synthInstance.maxHeartbeats 100000 in
theorem column_minor (a : ↥S) (p q : ℕ) (j : Fin m) :
    embed n m (minorPoly n (tags a)) * (Smooth.col a p q j).val =
      embed n m (minorPoly n (Function.update (tags a) j (p,q))) := by
  have h : (mat a).det • coeff a p q = (mat a).cramer (values S p q) := by
    apply Interpolation.injective
    rw [Matrix.mulVec_smul,eval_coeff,Matrix.mulVec_cramer]
  have hf : (mat a).det * coeff a p q j =
      inc S (minorPoly n (Function.update (tags a) j (p,q))) := by
    refine (congrFun h j).trans ?_
    rw [Matrix.cramer_apply,minorPoly,RingHom.map_det]
    congr 1
    ext i k : 1
    rw [Matrix.updateCol_apply]
    by_cases e : k = j
    · subst k
      rw [ite_eq_left rfl]
      change values S p q i =
        inc S (px n i ^ (Function.update (tags a) j (p,q) j).1 *
          py n i ^ (Function.update (tags a) j (p,q) j).2)
      rw [Function.update_self,map_mul,map_pow,map_pow]
      rfl
    · rw [ite_eq_right e]
      change mat a i k =
        inc S (px n i ^ (Function.update (tags a) j (p,q) k).1 *
          py n i ^ (Function.update (tags a) j (p,q) k).2)
      rw [Function.update_of_ne e]
      rfl
  rw [det_mat] at hf
  exact congrArg Subtype.val hf

end Words
end IsoComm.V19.Hilb.Frame

