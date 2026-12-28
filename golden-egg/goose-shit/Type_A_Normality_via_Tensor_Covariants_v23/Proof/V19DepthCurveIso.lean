import Proof.V19DepthCurveReduce

/-! # Explicit affine coordinates on the Vandermonde chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Matrix MvPolynomial
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ}

def theta (n m : ℕ) : XChart n m →+* K n m :=
  (IsFractionRing.map (K:=K n m) (L:=K n m) (j:=(param n m).toRingHom)
    (param_inj n m)).comp (ordered n m (xs n m)).val.toRingHom

lemma theta_inc (p : R n m) :
    theta n m (inc (xs n m) p) = embed n m (param n m p) := by
  change IsFractionRing.map (K:=K n m) (L:=K n m) (j:=(param n m).toRingHom)
    (param_inj n m) (embed n m p) = _
  rw [IsFractionRing.map,IsLocalization.map_eq]
  rfl

lemma theta_xp (n : ℕ) (i : Fin m) :
    theta n m (xp (xs n m) i) = embed n m (px n i) := by
  change theta n m (inc (xs n m) (px n i)) = _
  rw [theta_inc,param_px]

lemma theta_yp (n : ℕ) (i : Fin m) :
    theta n m (yp (xs n m) i) = embed n m (evaluate n i) := by
  change theta n m (inc (xs n m) (py n i)) = _
  rw [theta_inc,param_py]

lemma theta_coord (n : ℕ) (j : Fin m) : theta n m (coord n j) = embed n m (py n j) := by
  let u : Fin m → K n m := fun k => embed n m (px n k)
  have hu : Function.Injective u := (embed_inj n m).comp (px_inj n m)
  suffices h : (fun l : Fin m => theta n m (coord n l)) = fun l : Fin m => embed n m (py n l) from
    congrFun h j
  apply Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hu)
  funext i
  have h := congrArg (theta n m) (interpolate n i)
  simp only [map_sum,map_mul,map_pow,theta_xp,theta_yp,evaluate] at h
  simpa only [Matrix.mulVec,dotProduct,vandermonde_apply,u] using h

lemma theta_decode (p : R n m) : theta n m (decode n m p) = embed n m p := by
  have he : (theta n m).comp (decode n m).toRingHom = embed n m := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h : decode n m (C c) = inc (xs n m) (C c) := by
        have hg := decode_param (C c : R n m)
        rw [show param n m (C c) = C c from (param n m).commutes c] at hg
        exact hg
      change theta n m (decode n m (C c)) = _
      rw [h,theta_inc,show param n m (C c) = C c from (param n m).commutes c]
    · rintro ((i|i)|(k|k))
      · change theta n m (decode n m (zx m i)) = _
        rw [decode_zx]
        exact (theta_inc (zx m i)).trans (congrArg (embed n m) (param_zx m i))
      · change theta n m (decode n m (zy m i)) = _
        rw [decode_zy]
        exact (theta_inc (zy m i)).trans (congrArg (embed n m) (param_zy m i))
      · change theta n m (decode n m (px n k)) = _
        rw [decode_px,theta_xp]
        rfl
      · change theta n m (decode n m (py n k)) = _
        rw [decode_py,theta_coord]
        rfl
  exact DFunLike.congr_fun he p

lemma decode_injective (n m : ℕ) : Function.Injective (decode n m) := by
  intro p q h
  apply embed_inj n m
  rw [← theta_decode,← theta_decode,h]

def isoX (n m : ℕ) : XChart n m ≃ₐ[ℂ] R n m :=
  (AlgEquiv.ofBijective (decode n m) ⟨decode_injective n m,decode_surjective n m⟩).symm

@[simp] lemma isoX_symm (p : R n m) : (isoX n m).symm p = decode n m p := rfl

@[simp] lemma isoX_inc (p : R n m) :
    isoX n m (inc (xs n m) p) = param n m p := by
  apply (isoX n m).symm.injective
  rw [AlgEquiv.symm_apply_apply,isoX_symm,decode_param]

@[simp] lemma isoX_coord (n : ℕ) (j : Fin m) : isoX n m (coord n j) = py n j := by
  rw [← decode_py,← isoX_symm,AlgEquiv.apply_symm_apply]

end IsoComm.V19.Hilb.Curve
