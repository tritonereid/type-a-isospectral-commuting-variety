import Proof.V19DepthJetGlue

/-! # The x and y charts as an interpolation pair on the common open -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev xy (n m : ℕ) := xs n m ∪ ys n m

def fromX (n m : ℕ) : R n m →+* U (xy n m) :=
  (incl Finset.subset_union_left).comp (isoX n m).symm.toRingHom

def fromY (n m : ℕ) : R n m →+* U (xy n m) :=
  (incl Finset.subset_union_right).comp (isoY n m).symm.toRingHom

lemma fromX_iso (x : U (xs n m)) :
    fromX n m (isoX n m x) = incl Finset.subset_union_left x := by
  change incl Finset.subset_union_left ((isoX n m).symm (isoX n m x)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma fromY_iso (y : U (ys n m)) :
    fromY n m (isoY n m y) = incl Finset.subset_union_right y := by
  change incl Finset.subset_union_right ((isoY n m).symm (isoY n m y)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma fromX_param (p : R n m) : fromX n m (param n m p) = inc (xy n m) p := by
  rw [← isoX_inc,fromX_iso,incl_inc]

lemma fromY_param (p : R n m) :
    fromY n m (param n m p) = inc (xy n m) (swap n m p) := by
  have he := isoY_inc (swap n m p)
  rw [show swap n m (swap n m p) = p from (swap n m).symm_apply_apply p] at he
  rw [← he,fromY_iso,incl_inc]

lemma fromX_px (n : ℕ) (i : Fin m) : fromX n m (px n i) = inc (xy n m) (px n i) := by
  simpa only [param_px] using fromX_param (px n i)

lemma fromY_px (n : ℕ) (i : Fin m) : fromY n m (px n i) = inc (xy n m) (py n i) := by
  simpa only [param_px,swap_px] using fromY_param (px n i)

lemma incl_injective (h : S ⊆ T) : Function.Injective (incl h) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : U T => z.val) e)

lemma xy_pair (n m : ℕ) : Pair (fromX n m) (fromY n m) where
  constant c := by
    have h : param n m (C c) = C c := (param n m).commutes c
    have g : swap n m (C c) = C c := (swap n m).commutes c
    exact (show fromX n m (C c) = inc (xy n m) (C c) by
      simpa only [h] using fromX_param (C c : R n m)).trans
      (by simpa only [h,g] using (fromY_param (C c : R n m)).symm)
  x i := by
    rw [← param_zx m i,fromX_param,fromY_param,swap_zx]
  y i := by
    rw [← param_zy m i,fromX_param,fromY_param,swap_zy]
  left i := by rw [← param_py,fromX_param,fromY_px]
  right i := by rw [← param_py,fromY_param,swap_py,fromX_px]
  finj := (incl_injective Finset.subset_union_left).comp (isoX n m).symm.injective
  ginj := (incl_injective Finset.subset_union_right).comp (isoY n m).symm.injective

end IsoComm.V19.Hilb.Curve
