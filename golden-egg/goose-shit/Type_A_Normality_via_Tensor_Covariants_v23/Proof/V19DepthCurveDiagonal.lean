import Proof.V19DepthCurveAway

/-! # The two diagonal ideals on a curvilinear chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def incl (h : S ⊆ T) : U S →+* U T :=
  (Subalgebra.inclusion (ordered_mono h)).toRingHom

@[simp] lemma incl_inc (h : S ⊆ T) (f : R n m) :
    incl h (inc S f) = inc T f := rfl

lemma incl_val (h : S ⊆ T) (f : U S) :
    (incl h f).val = f.val := rfl

def dx (n : ℕ) (rep : Fin m → Fin m) (i : Fin m) : R n m := px n i - px n (rep i)
def dy (n : ℕ) (rep : Fin m → Fin m) (i : Fin m) : R n m := py n i - py n (rep i)

def J (S : Finset (Fin (count n m))) (rep : Fin m → Fin m) (D : Finset (Fin m)) :
    Ideal (U S) := Ideal.span ((fun i => inc S (dx n rep i)) '' ↑D)

def I (S : Finset (Fin (count n m))) (rep : Fin m → Fin m) (D : Finset (Fin m)) :
    Ideal (U S) := Ideal.span ((fun i => inc S (dy n rep i)) '' ↑D)

def unitX (n : ℕ) (rep : Fin m → Fin m) (i : Fin m) : U (xs n m) :=
  decode n m (diff n i (rep i))

def unitY (n : ℕ) (rep : Fin m → Fin m) (i : Fin m) : U (ys n m) :=
  (isoY n m).symm (diff n i (rep i))

variable (n : ℕ) (rep : Fin m → Fin m) (i : Fin m)

lemma unitX_mul :
    unitX n rep i * inc (xs n m) (dx n rep i) = inc (xs n m) (dy n rep i) := by
  apply (isoX n m).injective
  rw [unitX,← isoX_symm,map_mul,AlgEquiv.apply_symm_apply]
  simp only [dx,dy,isoX_inc,map_sub,param_px,param_py,diff_mul]

lemma unitY_mul :
    unitY n rep i * inc (ys n m) (dy n rep i) = inc (ys n m) (dx n rep i) := by
  apply (isoY n m).injective
  rw [unitY,map_mul,AlgEquiv.apply_symm_apply]
  simp only [dx,dy,isoY_inc,map_sub,swap_py,swap_px,param_px,param_py,diff_mul]

end IsoComm.V19.Hilb.Curve
