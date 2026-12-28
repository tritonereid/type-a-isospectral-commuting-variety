import Proof.PivotCut
import Proof.Layer

/-!
# The cut substitution is a pair arc

The triangular change followed by scaling is a specialization of the
universal arc. In particular it retains the pair order of vanishing.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Pivot
variable {n r d : ℕ} {P : PolyR n r} (i j : Fin n) (c : Fin r)

set_option maxHeartbeats 500000 in
theorem arc_div (h : i ≠ j) (hp : AtPair i j d P) :
    Polynomial.X ^ d ∣ TwoColumn.scale (weight i j c)
      ((cut i j c h).apply (shiftY i j P)) := by
  let D := cut i j c h
  let L := ((TwoColumn.scale (K := ℂ) (weight i j c)).comp D.apply).comp (shiftY i j)
  let u (a : Fin r) : Polynomial (PolyR n r) :=
    if a < c then -Polynomial.C (X (gVar a i) : PolyR n r)
    else if c < a then Polynomial.C (X (gVar a j)) else 0
  let Z : VarsR n r → Polynomial (PolyR n r)
    | .inl (a,k) => if k = j then u a else L (X (gVar a k))
    | .inr (.inl k) => if k = j then Polynomial.C (X (xVar j)) else L (X (xVar k))
    | .inr (.inr k) => if k = j then Polynomial.C (X (yVar j)) else L (X (yVar k))
  have hL : L = aeval (R := ℂ) (pairArc i j Z) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,k⟩|k|k) <;> rw [aeval_X] <;> by_cases e : k = j
    · subst k
      simp only [pairArc,Z,gVar,h,↓reduceIte,L,AlgHom.comp_apply,shiftY_X,yVar,
        reduceCtorEq,TwoColumn.Change.apply_X]
      rcases lt_trichotomy a c with ha | rfl | ha
      · simp [D,cut,base,marked,weight,gVar,TwoColumn.scale,u,h,h.symm,ha,not_lt_of_ge ha.le]
      · simp [D,cut,base,marked,weight,gVar,TwoColumn.scale,u,h,h.symm]
      · simp [D,cut,base,marked,weight,gVar,TwoColumn.scale,u,h,h.symm,ha,not_lt_of_ge ha.le]
    · simp only [pairArc,Z,gVar,e,↓reduceIte]
    · subst k
      simp [pairArc,Z,xVar,h,L,yVar,TwoColumn.Change.apply_X,D,cut,base,marked,weight,
        TwoColumn.scale]
    · simp only [pairArc,Z,xVar,e,↓reduceIte]
    · subst k
      simp [pairArc,Z,yVar,h,L,TwoColumn.Change.apply_X,D,cut,base,marked,weight,
        TwoColumn.scale]
    · simp only [pairArc,Z,yVar,e,↓reduceIte]
  change Polynomial.X ^ d ∣ L P
  rw [hL]
  exact lift_of_pair hp Z

theorem x_nonzero (h : i ≠ j) :
    (TwoColumn.scale (weight i j c)
      ((cut i j c h).apply (X (xVar j) : PolyR n r))).eval 0 ≠ 0 := by
  simp [TwoColumn.Change.apply_X,cut,base,marked,weight,xVar,TwoColumn.scale,h,
    Polynomial.eval_add,Polynomial.eval_mul]

end IsoComm.Chart.Pivot
