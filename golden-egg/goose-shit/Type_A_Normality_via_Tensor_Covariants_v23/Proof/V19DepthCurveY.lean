import Proof.V19DepthCurveChange

/-! # The curvilinear chart with primary coordinate y -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Coloring MvPolynomial Matrix
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ}

def swap (n m : ℕ) : R n m ≃ₐ[ℂ] R n m :=
  renameEquiv ℂ (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

@[simp] lemma swap_zx (m : ℕ) (i : Fin n) : swap n m (zx m i) = zx m i := rename_X _ _
@[simp] lemma swap_zy (m : ℕ) (i : Fin n) : swap n m (zy m i) = zy m i := rename_X _ _
@[simp] lemma swap_px (n : ℕ) (k : Fin m) : swap n m (px n k) = py n k := rename_X _ _
@[simp] lemma swap_py (n : ℕ) (k : Fin m) : swap n m (py n k) = px n k := rename_X _ _

lemma swap_symm (n m : ℕ) : (swap n m).symm = swap n m := rfl

lemma swap_equivariant (n m : ℕ) : Equivariant (swap n m) := by
  intro σ p
  have h : (qPoly σ).comp (swap n m).toAlgHom =
      (swap n m).toAlgHom.comp (qPoly σ) := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change qPoly σ (swap n m (zx m i)) = swap n m (qPoly σ (zx m i))
      simp
    · change qPoly σ (swap n m (zy m i)) = swap n m (qPoly σ (zy m i))
      simp
    · change qPoly σ (swap n m (px n k)) = swap n m (qPoly σ (px n k))
      simp
    · change qPoly σ (swap n m (py n k)) = swap n m (qPoly σ (py n k))
      simp
  exact DFunLike.congr_fun h p

def yPowers (m : ℕ) : Box m := fun j => (⟨0,Nat.zero_lt_of_lt j.isLt⟩,j)

lemma swap_delta (n m : ℕ) : swap n m (delta n (powers m)) = delta n (yPowers m) := by
  rw [delta,delta,← AlgEquiv.coe_toAlgHom,AlgHom.map_det]
  congr 1
  ext i j : 1
  change swap n m (evalMatrix n (powers m) i j) = _
  simp [evalMatrix,powers,yPowers]

lemma yPowers_ne (n m : ℕ) : delta n (yPowers m) ≠ 0 := by
  rw [← swap_delta]
  exact (map_ne_zero_iff _ (swap n m).injective).mpr (powers_ne _ _)

def yindex (n m : ℕ) : Fin (count n m) :=
  (index n m).symm ⟨yPowers m,yPowers_ne n m⟩

@[simp] lemma index_y (n m : ℕ) : (index n m (yindex n m)).val = yPowers m := by
  simp [yindex]

abbrev ys (n m : ℕ) : Finset (Fin (count n m)) := {yindex n m}
abbrev YChart (n m : ℕ) := U (ys n m)

lemma patch_Y (n m : ℕ) :
    ordered n m (ys n m) = patch (swap n m (delta n (powers m))) := by
  rw [ys,patch_eq,index_y,swap_delta]

def isoY (n m : ℕ) : YChart n m ≃ₐ[ℂ] R n m :=
  isoAt (swap_equivariant n m) (patch_Y n m)

lemma isoY_inc (p : R n m) :
    isoY n m (inc (ys n m) p) = param n m (swap n m p) :=
  isoAt_inc _ _ _

lemma isoY_coord (n : ℕ) (j : Fin m) :
    ((isoY n m).symm (py n j)).val =
      embed n m (swap n m (replacing n j)) / embed n m (delta n (yPowers m)) := by
  rw [isoY,isoAt_ratio,swap_delta]

@[simp] lemma isoY_xp (n : ℕ) (k : Fin m) :
    isoY n m (xp (ys n m) k) = evaluate n k := by
  change isoY n m (inc (ys n m) (px n k)) = _
  rw [isoY_inc,swap_px,param_py]

@[simp] lemma isoY_yp (n : ℕ) (k : Fin m) :
    isoY n m (yp (ys n m) k) = px n k := by
  change isoY n m (inc (ys n m) (py n k)) = _
  rw [isoY_inc,swap_py,param_px]

@[simp] lemma isoX_xp (n : ℕ) (k : Fin m) :
    isoX n m (xp (xs n m) k) = px n k := by
  change isoX n m (inc (xs n m) (px n k)) = _
  rw [isoX_inc,param_px]

@[simp] lemma isoX_yp (n : ℕ) (k : Fin m) :
    isoX n m (yp (xs n m) k) = evaluate n k := by
  change isoX n m (inc (xs n m) (py n k)) = _
  rw [isoX_inc,param_py]

end IsoComm.V19.Hilb.Curve
