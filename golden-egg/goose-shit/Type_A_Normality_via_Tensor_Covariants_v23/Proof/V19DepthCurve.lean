import Proof.V19DepthBasis

/-!
# The curvilinear chart with primary coordinate x

The polynomial target is a second copy of the coordinate ring. Its y-slots
index coefficients of the degree less than m interpolation polynomial.
The inverse chart map is polynomial in those coefficients. The coefficients
themselves are the prescribed ratios of determinants.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Matrix MvPolynomial Cx Coloring
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ}

def xindex (n m : ℕ) : Fin (count n m) :=
  (index n m).symm ⟨powers m,powers_ne n m⟩

@[simp] lemma index_x (n m : ℕ) : (index n m (xindex n m)).val = powers m := by
  simp [xindex]

abbrev xs (n m : ℕ) : Finset (Fin (count n m)) := {xindex n m}

abbrev XChart (n m : ℕ) := U (xs n m)

def slot (n m : ℕ) : ↥(xs n m) := ⟨xindex n m,Finset.mem_singleton_self _⟩

def coord (n : ℕ) (j : Fin m) : XChart n m :=
  Interpolation.coeff (slot n m) 0 1 j

lemma vandermonde_eq (n m : ℕ) : evalMatrix n (powers m) = vandermonde (px n) := by
  ext i j : 1
  simp [evalMatrix,powers,vandermonde_apply]

lemma entry (n m : ℕ) (i j : Fin m) :
    Interpolation.mat (slot n m) i j = xp (xs n m) i ^ j.val := by
  rw [Interpolation.mat_apply,Interpolation.values]
  simp [Interpolation.box,slot,powers]

lemma interpolate (n : ℕ) (k : Fin m) :
    ∑ j : Fin m, xp (xs n m) k ^ j.val * coord n j = yp (xs n m) k := by
  have h := Interpolation.sum_coeff (slot n m) 0 1 k
  simp only [entry,Interpolation.values,pow_zero,pow_one,one_mul] at h
  exact h

def replacing (n : ℕ) (j : Fin m) : R n m :=
  ((vandermonde (px n)).updateCol j (py n)).det

theorem coord_ratio (n : ℕ) (j : Fin m) :
    (coord n j).val = embed n m (replacing n j) / embed n m (delta n (powers m)) := by
  let S := xs n m
  let a := slot n m
  let M := Interpolation.mat a
  have ht : M *ᵥ coord n = yp S := by
    funext i
    change ∑ l, Interpolation.mat (slot n m) i l * coord n l = yp (xs n m) i
    simp only [entry]
    exact interpolate n i
  have h : M.cramer (yp S) = (M.det • coord n) := by
    apply Interpolation.injective a
    rw [show Interpolation.mat a = M from rfl,mulVec_cramer,mulVec_smul,ht]
  have hd : M.det = inc S (delta n (powers m)) := by
    rw [Interpolation.det_mat]
    simp [a,Interpolation.box,slot,S]
  have hr : M.cramer (yp S) j = inc S (replacing n j) := by
    rw [cramer_apply,replacing,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol]
    have hv : M = (vandermonde (px n)).map (inc S) := by
      ext r l : 1
      dsimp only [M,a]
      rw [entry,Matrix.map_apply,vandermonde_apply,map_pow]; rfl
    rw [hv]
    rfl
  apply (eq_div_iff (mt embed_zero.mp (powers_ne n m))).mpr
  have he := congrFun h j
  rw [hr,Pi.smul_apply,smul_eq_mul,hd,mul_comm] at he
  exact congrArg (fun x : XChart n m => x.val) he.symm

def evaluate (n : ℕ) (k : Fin m) : R n m := ∑ j : Fin m, px n k ^ j.val * py n j

def param (n m : ℕ) : R n m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (Sum.elim (zx m) (zy m)) (Sum.elim (px n) (evaluate n)))

def decode (n m : ℕ) : R n m →ₐ[ℂ] XChart n m :=
  aeval (Sum.elim (Sum.elim (Xe (xs n m)) (Ye (xs n m))) (Sum.elim (xp (xs n m)) (coord n)))

@[simp] lemma param_zx (m : ℕ) (i : Fin n) : param n m (zx m i) = zx m i :=
  aeval_X _ _
@[simp] lemma param_zy (m : ℕ) (i : Fin n) : param n m (zy m i) = zy m i :=
  aeval_X _ _
@[simp] lemma param_px (n : ℕ) (i : Fin m) : param n m (px n i) = px n i :=
  aeval_X _ _
@[simp] lemma param_py (n : ℕ) (i : Fin m) : param n m (py n i) = evaluate n i :=
  aeval_X _ _

@[simp] lemma decode_zx (m : ℕ) (i : Fin n) : decode n m (zx m i) = Xe (xs n m) i :=
  aeval_X _ _
@[simp] lemma decode_zy (m : ℕ) (i : Fin n) : decode n m (zy m i) = Ye (xs n m) i :=
  aeval_X _ _
@[simp] lemma decode_px (n : ℕ) (i : Fin m) : decode n m (px n i) = xp (xs n m) i :=
  aeval_X _ _
@[simp] lemma decode_py (n : ℕ) (i : Fin m) : decode n m (py n i) = coord n i :=
  aeval_X _ _

lemma decode_eval (n : ℕ) (i : Fin m) : decode n m (evaluate n i) = yp (xs n m) i := by
  simp only [evaluate,map_sum,map_mul,map_pow,decode_px,decode_py]
  exact interpolate n i

lemma decode_param (p : R n m) : decode n m (param n m p) = inc (xs n m) p := by
  have he : (decode n m).comp (param n m) =
      IsScalarTower.toAlgHom ℂ (R n m) (XChart n m) := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · exact (congrArg (decode n m) (param_zx m i)).trans (decode_zx m i)
    · exact (congrArg (decode n m) (param_zy m i)).trans (decode_zy m i)
    · exact (congrArg (decode n m) (param_px n k)).trans (decode_px n k)
    · exact (congrArg (decode n m) (param_py n k)).trans (decode_eval n k)
  exact DFunLike.congr_fun he p

lemma param_inj (n m : ℕ) : Function.Injective (param n m) := by
  intro p q h
  apply inc_inj (xs n m)
  rw [← decode_param,← decode_param,h]

end IsoComm.V19.Hilb.Curve
