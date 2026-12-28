import Proof.V19DepthCurveY

/-!
# Curvilinear opens for arbitrary primary coordinates x + t y

The denominator is the Vandermonde determinant of the chosen coordinate.
The chart is an affine polynomial ring for every complex slope.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial Matrix Cx Coloring
variable {n m : ℕ}

def primary (n : ℕ) (t : ℂ) (k : Fin m) : R n m := px n k + C t * py n k

def tilt (n m : ℕ) (t : ℂ) : R n m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (Sum.elim (zx m) (zy m)) (Sum.elim (primary n t) (py n)))

@[simp] lemma tilt_px (n : ℕ) (t : ℂ) (k : Fin m) :
    tilt n m t (px n k) = primary n t k := aeval_X _ _
@[simp] lemma tilt_py (n : ℕ) (t : ℂ) (k : Fin m) :
    tilt n m t (py n k) = py n k := aeval_X _ _
@[simp] lemma tilt_zx (m : ℕ) (t : ℂ) (i : Fin n) :
    tilt n m t (zx m i) = zx m i := aeval_X _ _
@[simp] lemma tilt_zy (m : ℕ) (t : ℂ) (i : Fin n) :
    tilt n m t (zy m i) = zy m i := aeval_X _ _

lemma tilt_inv (n m : ℕ) (t : ℂ) :
    (tilt n m (-t)).comp (tilt n m t) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  rintro ((i|i)|(k|k)) <;>
    simp [tilt,primary,zx,zy,px,py]

def shear (n m : ℕ) (t : ℂ) : R n m ≃ₐ[ℂ] R n m :=
  AlgEquiv.ofAlgHom (tilt n m t) (tilt n m (-t))
    (by simpa using tilt_inv n m (-t)) (tilt_inv n m t)

lemma shear_apply (t : ℂ) (p : R n m) : shear n m t p = tilt n m t p := rfl
lemma shear_symm (t : ℂ) (p : R n m) : (shear n m t).symm p = tilt n m (-t) p := rfl

lemma shear_equivariant (n m : ℕ) (t : ℂ) : Equivariant (shear n m t) := by
  intro σ p
  have h : (qPoly σ).comp (tilt n m t) = (tilt n m t).comp (qPoly σ) := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change qPoly σ (tilt n m t (zx m i)) = tilt n m t (qPoly σ (zx m i))
      simp
    · change qPoly σ (tilt n m t (zy m i)) = tilt n m t (qPoly σ (zy m i))
      simp
    · change qPoly σ (tilt n m t (px n k)) = tilt n m t (qPoly σ (px n k))
      rw [tilt_px,q_px,tilt_px,primary,primary,map_add,map_mul,q_px,q_py,
        show qPoly σ (C t : R n m) = C t from (qPoly σ).commutes t]
    · change qPoly σ (tilt n m t (py n k)) = tilt n m t (qPoly σ (py n k))
      simp
  exact DFunLike.congr_fun h p

def slopeDet (n m : ℕ) (t : ℂ) : R n m := (vandermonde (primary n t)).det

lemma shear_delta (n m : ℕ) (t : ℂ) :
    shear n m t (delta n (powers m)) = slopeDet n m t := by
  rw [shear_apply,delta,vandermonde_eq,slopeDet,AlgHom.map_det]
  congr 1
  ext i j : 1
  change tilt n m t (vandermonde (px n) i j) = _
  rw [vandermonde_apply,vandermonde_apply,map_pow,tilt_px]

lemma slope_ne (n m : ℕ) (t : ℂ) : slopeDet n m t ≠ 0 := by
  rw [← shear_delta]
  exact (map_ne_zero_iff _ (shear n m t).injective).mpr (powers_ne _ _)

lemma slope_mem (n m : ℕ) (t : ℂ) : slopeDet n m t ∈ altIdeal n m := by
  rw [← shear_delta]
  exact (shear_equivariant n m t).image_delta _

def slope (n m : ℕ) (t : ℂ) := patch (slopeDet n m t)

lemma patch_slope (n m : ℕ) (t : ℂ) :
    slope n m t = patch (shear n m t (delta n (powers m))) := by rw [slope,shear_delta]

def isoSlope (n m : ℕ) (t : ℂ) : slope n m t ≃ₐ[ℂ] R n m :=
  isoAt (shear_equivariant n m t) (patch_slope n m t)

lemma isoSlope_inc (t : ℂ) (p : R n m) :
    isoSlope n m t (algebraMap (R n m) (slope n m t) p) = param n m (tilt n m (-t) p) :=
  isoAt_inc _ _ _

lemma isoSlope_coord (n : ℕ) (t : ℂ) (j : Fin m) :
    ((isoSlope n m t).symm (py n j)).val =
      embed n m (shear n m t (replacing n j)) / embed n m (slopeDet n m t) := by
  rw [isoSlope,isoAt_ratio,shear_delta]

lemma isoSlope_primary (n : ℕ) (t : ℂ) (k : Fin m) :
    isoSlope n m t (algebraMap (R n m) (slope n m t) (primary n t k)) = px n k := by
  have h : tilt n m (-t) (primary n t k) = px n k := by
    rw [← tilt_px]
    exact DFunLike.congr_fun (tilt_inv n m t) _
  rw [isoSlope_inc,h,param_px]

lemma isoSlope_py (n : ℕ) (t : ℂ) (k : Fin m) :
    isoSlope n m t (algebraMap (R n m) (slope n m t) (py n k)) = evaluate n k := by
  rw [isoSlope_inc,tilt_py,param_py]

lemma isoSlope_px (n : ℕ) (t : ℂ) (k : Fin m) :
    isoSlope n m t (algebraMap (R n m) (slope n m t) (px n k)) =
      px n k - C t * evaluate n k := by
  rw [isoSlope_inc,tilt_px,primary,map_add,map_mul,param_px,param_py,
    show param n m (C (-t)) = C (-t) from (param n m).commutes (-t),map_neg,neg_mul,
    sub_eq_add_neg]

end IsoComm.V19.Hilb.Curve
