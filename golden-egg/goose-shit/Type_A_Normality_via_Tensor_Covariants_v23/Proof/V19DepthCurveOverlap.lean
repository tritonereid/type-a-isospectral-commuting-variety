import Proof.V19DepthCurveSlope
import Mathlib.Algebra.Ring.GeomSum

/-!
# Transition functions between the curvilinear charts

The ratio of the two Vandermonde determinants is the product of the
pairwise divided differences. On a collision, the corresponding factor
is the ordinary derivative of the interpolation polynomial.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial Matrix
variable {n m : ℕ}

def diff (n : ℕ) (j i : Fin m) : R n m :=
  ∑ l : Fin m, (∑ r ∈ Finset.range l.val, px n j ^ r * px n i ^ (l.val - 1 - r)) * py n l

lemma diff_mul (n : ℕ) (j i : Fin m) :
    diff n j i * (px n j - px n i) = evaluate n j - evaluate n i := by
  rw [diff,Finset.sum_mul,evaluate,evaluate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_right_comm,geom_sum₂_mul,sub_mul]

def derivative (n : ℕ) (i : Fin m) : R n m :=
  ∑ l : Fin m, (l.val : R n m) * px n i ^ (l.val - 1) * py n l

lemma diff_self (n : ℕ) (i : Fin m) : diff n i i = derivative n i := by
  simp only [diff,geom_sum₂_self,derivative]

lemma diff_specialize {A : Type*} [CommRing A] (f : R n m →+* A)
    {i j : Fin m} (h : f (px n j) = f (px n i)) :
    f (diff n j i) = f (derivative n i) := by
  rw [← diff_self]
  simp only [diff,map_sum,map_mul,map_pow,h]

def jac (n m : ℕ) : R n m :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, diff n j i

def jacSlope (n m : ℕ) (t : ℂ) : R n m :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 + C t * diff n j i)

lemma param_delta_y (n m : ℕ) :
    param n m (delta n (yPowers m)) = jac n m * delta n (powers m) := by
  have he : evalMatrix n (yPowers m) = vandermonde (py n) := by
    ext i j : 1
    simp [evalMatrix,yPowers,vandermonde_apply]
  rw [delta,delta,vandermonde_eq,he,det_vandermonde,det_vandermonde,jac]
  simp only [map_prod,map_sub,param_py,← Finset.prod_mul_distrib,diff_mul]

lemma param_delta_slope (n m : ℕ) (t : ℂ) :
    param n m (slopeDet n m t) = jacSlope n m t * delta n (powers m) := by
  rw [slopeDet,delta,vandermonde_eq,det_vandermonde,det_vandermonde,jacSlope]
  simp only [map_prod,map_sub,primary,map_add,map_mul,param_px,param_py,
    show param n m (C t) = C t from (param n m).commutes t,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [add_mul,one_mul,mul_assoc,diff_mul,mul_sub,add_sub_add_comm]

theorem transition_x {f g : R n m} (h : param n m f = g * delta n (powers m)) :
    (decode n m g).val = embed n m f / embed n m (delta n (powers m)) := by
  have hp : decode n m (delta n (powers m)) = inc (xs n m) (delta n (powers m)) := by
    rw [← decode_param,param_power]
  have he := congrArg (decode n m) h
  rw [decode_param,map_mul,hp] at he
  exact (eq_div_iff (mt embed_zero.mp (powers_ne n m))).mpr
    (congrArg (fun x : XChart n m => x.val) he.symm)

lemma transition_y (n m : ℕ) :
    (decode n m (jac n m)).val = ratio (yPowers m) (index n m (xindex n m)) := by
  rw [ratio,index_x]
  exact transition_x (param_delta_y n m)

lemma transition_slope (n m : ℕ) (t : ℂ) :
    (decode n m (jacSlope n m t)).val =
      embed n m (slopeDet n m t) / embed n m (delta n (powers m)) :=
  transition_x (param_delta_slope n m t)

lemma shear_slope (n m : ℕ) (t u : ℂ) :
    shear n m t (slopeDet n m (u-t)) = slopeDet n m u := by
  rw [slopeDet,slopeDet,shear_apply,AlgHom.map_det]
  congr 1
  ext i j : 1
  change tilt n m t (vandermonde (primary n (u-t)) i j) = _
  rw [vandermonde_apply,vandermonde_apply,map_pow]
  congr 1
  rw [primary,primary,map_add,map_mul,tilt_px,tilt_py,primary,
    show tilt n m t (C (u-t)) = C (u-t) from (tilt n m t).commutes _,map_sub]
  ring

lemma transition_slopes (n m : ℕ) (t u : ℂ) :
    ((isoSlope n m t).symm (jacSlope n m (u-t))).val =
      embed n m (slopeDet n m u) / embed n m (slopeDet n m t) := by
  change field (shear n m t) (decode n m (jacSlope n m (u-t))).val = _
  rw [transition_slope,map_div₀,field_embed,field_embed,shear_slope,shear_delta]

lemma transition_yx (n m : ℕ) :
    ((isoY n m).symm (jac n m)).val =
      embed n m (delta n (powers m)) / embed n m (delta n (yPowers m)) := by
  change field (swap n m) (decode n m (jac n m)).val = _
  have he : swap n m (delta n (yPowers m)) = delta n (powers m) := by
    rw [← swap_delta]
    exact (swap n m).symm_apply_apply _
  rw [transition_y,ratio,index_x,map_div₀,field_embed,field_embed,he,swap_delta]

end IsoComm.V19.Hilb.Curve
